"""Extract finite information-flow rules from both pinned Clang translation units."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "proofs" / "FlowSites.lean"
sys.path.insert(0, str(ROOT / "tests"))
from defensive_invariants import PINS
from wp import GROUPS
from source_scalars import ast, callee, children, kind, require

# Pointer *locations* are public. Scalar parameters are private by default.
LOW = {
    "attempt": {"span"}, "sample": {"s"}, "put_field": {"i", "bits"},
    "field": {"i", "bits"}, "radix": {"tag"}, "lp_bytes": {"tag"},
    "width": {"tag"}, "encode": {"tag"}, "decode": {"tag"},
    "frame": {"tag", "len"}, "lp_new": {"budget", "len"},
    "lp_sign": {"tag", "len", "sig_len", "limit"},
    "lp_recover": {"tag", "len", "sig_len", "pk_len"}, "xof": {"len", "n"},
}
PUBLIC_RESULTS = {"radix", "width", "lp_bytes", "decode", "lp_new", "lp_sign",
                  "lp_recover", "xof", "expand_matrix"}
# A caller may observe only the listed status, never the callee's workspace.
STATUS = {("lp_sign", "attempt"), ("lp_sign", "encode"), ("lp_new", "expand_key")}
EXTERNAL = set("""
CRYPTO_clear_free CRYPTO_malloc CRYPTO_zalloc CRYPTO_memcmp OPENSSL_cleanse RAND_priv_bytes
EVP_PKEY_Q_keygen EVP_PKEY_free EVP_PKEY_get_raw_private_key EVP_PKEY_get_raw_public_key
EVP_MD_CTX_free EVP_MD_CTX_new EVP_DigestFinalXOF EVP_DigestInit_ex EVP_DigestUpdate
EVP_shake128 EVP_shake256 EVP_PKEY_new_raw_public_key_ex EVP_DigestVerify
EVP_DigestVerifyInit memcpy memset
""".split())
# Branch-specific decisions. The same variable remains private everywhere else.
DECISIONS = {
    ("attempt", "select", ("full",)): "buffers_complete",
    ("decode", "select", ("z",)): "response_sign",
    ("decode", "short", ("mag",)): "zero_magnitude",
    ("decode", "if", ("k", "mag", "span")): "outside_interval",
    ("decode", "if", ("carry",)): "nonzero_carry",
}
PRIVATE = frozenset({0})
EMPTY = frozenset()


def canonical(name):
    return name.replace("lp44_", "lp_")


def params(fn):
    return [p for p in children(fn) if kind(p) == "ParmVarDecl"]


def low_param(name, p):
    return "*" in p["type"]["qualType"] or p["name"] in LOW.get(name, ())


def walk(n):
    if n:
        yield n
        for child in children(n):
            yield from walk(child)


def direct(n):
    return canonical(callee(children(n)[0]))


def root(n):
    while kind(n) in {"ImplicitCastExpr", "ParenExpr"}:
        n, = children(n)
    return n


class Extract:
    def __init__(self, name, functions):
        self.name = name
        self.functions = functions
        self.fn = functions[name]
        self.tree = children(self.fn)[-1]
        self.slots, self.names = {}, {0: "private", 1: "observation"}
        self.rules, self.stats, self.releases = [], Counter(), Counter()
        for item in params(self.fn) + [n for n in walk(self.tree) if kind(n) == "VarDecl"]:
            i = len(self.names)
            self.names[i] = item["name"]
            self.slots[item["id"]] = i
        self.budget = len(self.names)
        self.names[self.budget] = "key.left"
        for p in params(self.fn):
            if not low_param(name, p):
                self.rule(self.slots[p["id"]], PRIVATE, "private_parameter")
        self.stmt(self.tree)

    def rule(self, dst, deps, tag):
        self.rules.append((dst, sorted(deps), tag))
        self.stats[tag] += 1

    def release(self, label):
        self.releases[self.name + "." + label] += 1
        self.rule(1, EMPTY, "event_" + label)
        return EMPTY

    def observe(self, deps, tag):
        key = self.name, tag, tuple(sorted(self.names[i] for i in deps))
        if key in DECISIONS:
            self.release(DECISIONS[key])
        else:
            self.rule(1, deps, tag)

    def lvalue(self, n):
        """Return address dependencies and value slot. Zero is opaque memory."""
        k, c = kind(n), children(n)
        if k == "ParenExpr":
            return self.lvalue(c[0])
        if k == "DeclRefExpr":
            ref = n["referencedDecl"]
            if ref["id"] in self.slots:
                return EMPTY, self.slots[ref["id"]]
            require(ref["name"] == "label" and ref["kind"] == "VarDecl", "Global object")
            return EMPTY, 0
        if k == "MemberExpr":
            address = self.expr(c[0]) if n["isArrow"] else self.lvalue(c[0])[0]
            self.observe(address, "member")
            return address, self.budget if n["name"] == "left" else 0
        if k == "ArraySubscriptExpr":
            address = self.expr(c[0]) | self.expr(c[1])
            self.observe(address, "index")
            base = root(c[0])
            if (self.name in {"lp_bytes", "expand_matrix"} and kind(base) == "DeclRefExpr"
                    and base["referencedDecl"]["name"] == "bytes"):
                # Immutable size table or same public matrix stream in both runs.
                return address, self.slots[base["referencedDecl"]["id"]]
            return address, 0
        if k == "UnaryOperator" and n["opcode"] == "*":
            address = self.expr(c[0])
            self.observe(address, "deref")
            return address, 0
        raise ValueError(f"Unknown lvalue {k}")

    def call(self, n):
        name = direct(n)
        self.stats["call"] += 1
        values = [self.expr(x) for x in children(n)[1:]]
        if name in self.functions:
            ps = params(self.functions[name])
            require(len(values) == len(ps), "Call arity")
            for p, deps in zip(ps, values):
                if low_param(name, p):
                    self.observe(deps, "argument")
            if (self.name, name) in STATUS:
                return self.release(name + "_status")
            return EMPTY if name in PUBLIC_RESULTS else PRIVATE
        require(name in EXTERNAL, "Unmodeled external " + name)
        for deps in values:
            self.observe(deps, "external_argument")
        if name == "CRYPTO_memcmp":
            # Only the equality decision at the publication gate is visible.
            if self.name == "lp_sign":
                return self.release("comparison")
            return PRIVATE
        # Conditional on equal provider outcomes, lengths and allocation addresses.
        return EMPTY

    def expr(self, n):
        k, c = kind(n), children(n)
        op = n.get("opcode")
        if k in {"IntegerLiteral", "StringLiteral"}:
            return EMPTY
        if k == "UnaryExprOrTypeTraitExpr":
            require(n["name"] == "sizeof", "Unexpected trait")
            return EMPTY  # no VLA in the pinned source
        if k == "DeclRefExpr" and n["referencedDecl"]["kind"] == "EnumConstantDecl":
            return EMPTY
        if k == "ImplicitCastExpr" and n["castKind"] == "ArrayToPointerDecay":
            if kind(c[0]) == "StringLiteral":
                return EMPTY
            return self.lvalue(c[0])[0]
        if k in {"ImplicitCastExpr", "CStyleCastExpr", "ParenExpr"}:
            return self.expr(c[0])
        if k in {"DeclRefExpr", "MemberExpr", "ArraySubscriptExpr"}:
            addr, slot = self.lvalue(n)
            return addr | {slot}
        if k == "CallExpr":
            return self.call(n)
        if k == "ConditionalOperator":
            guard = self.expr(c[0])
            self.observe(guard, "select")
            return guard | self.expr(c[1]) | self.expr(c[2])
        if k == "InitListExpr":
            return EMPTY.union(*(self.expr(x) for x in c))
        if k == "UnaryOperator":
            if op == "&":
                addr, slot = self.lvalue(c[0])
                if slot:
                    var = self.names[slot]
                    require((self.name == "lp_new" and var in {"len", "n"}) or
                            "[" in c[0]["type"]["qualType"] or
                            c[0]["type"]["qualType"] == "poly", "Escaping scalar " + var)
                self.observe(addr, "address")
                return addr
            if op == "*":
                addr, slot = self.lvalue(n)
                return addr | {slot}
            if op in {"++", "--"}:
                addr, slot = self.lvalue(c[0])
                self.rule(slot, addr | {slot}, "increment")
                return addr | {slot}
            require(op in {"-", "!", "~"}, "Unary operation")
            return self.expr(c[0])
        if k == "CompoundAssignOperator" or (k == "BinaryOperator" and op == "="):
            addr, slot = self.lvalue(c[0])
            deps = self.expr(c[1])
            if op != "=":
                deps = deps | addr | {slot}
            if "*" in n["type"]["qualType"]:
                self.observe(deps, "pointer")
            self.rule(slot, deps, "write")
            return deps
        if k == "BinaryOperator":
            left, right = self.expr(c[0]), self.expr(c[1])
            if op in {"&&", "||"}:
                self.observe(left, "short")
            if "*" in n["type"]["qualType"]:
                self.observe(left | right, "pointer")
            return left | right
        raise ValueError(f"Unknown expression {k}")

    def stmt(self, n):
        k, c = kind(n), children(n)
        if k in {"CompoundStmt", "DeclStmt", "LabelStmt"}:
            for x in c:
                self.stmt(x)
        elif k == "VarDecl":
            require(len(c) <= 1, "Unexpected initializer")
            if c:
                self.rule(self.slots[n["id"]], self.expr(c[0]), "initializer")
        elif k in {"IfStmt", "WhileStmt"}:
            self.observe(self.expr(c[0]), "if" if k == "IfStmt" else "loop")
            for x in c[1:]:
                self.stmt(x)
        elif k == "ForStmt":
            init, missing, cond, inc, body = c
            require(not missing and init and cond and body, "Loop form")
            self.stmt(init)
            self.observe(self.expr(cond), "loop")
            self.stmt(body)
            if inc:
                self.expr(inc)
        elif k == "ReturnStmt":
            if c:
                deps = self.expr(c[0])
                if self.name in PUBLIC_RESULTS:
                    self.observe(deps, "public_result")
        elif k in {"BreakStmt", "GotoStmt"}:
            require(not c, "Computed jump")
        else:
            self.expr(n)

    def certificate(self):
        hidden = {0}
        while True:
            more = {dst for dst, src, _ in self.rules if hidden.intersection(src)}
            if more <= hidden:
                break
            hidden |= more
        for dst, src, tag in self.rules:
            if dst == 1 and hidden.intersection(src):
                raise ValueError(f"{self.name} unclosed {tag} obligation, "
                                 f"{[self.names[i] for i in src]}")
        slots = ", ".join(f"{i}={name}" for i, name in self.names.items() if i >= 2)
        text = ["-- " + slots, f"def site_{self.name} : Certificate :=", f"  ⟨{sorted(hidden - {0})}, ["]
        for dst, src, tag in self.rules:
            text.append(f"    ⟨{dst}, {src}⟩, -- {tag}")
        text[-1] = text[-1].replace("⟩, --", "⟩ --")
        text += ["  ]⟩", f"theorem safe_{self.name} : checked site_{self.name} = true := by "
                 "decide", ""]
        return "\n".join(text)


def extract(clang, mode):
    unit = ast(clang, mode)
    local = {canonical(f["name"]): f for f in unit if kind(f) == "FunctionDecl"
             and any(kind(n) == "CompoundStmt" for n in children(f))}
    todo = ["lp_new", "lp_free", "lp_sign", "lp_recover", "lp_bytes"]
    fns, external = {}, set()
    while todo:
        name = todo.pop()
        if name not in local:
            external.add(name)
        elif name not in fns:
            fns[name] = local[name]
            todo.extend(direct(n) for n in walk(local[name]) if kind(n) == "CallExpr")
    require(len(fns) == 30 and external == EXTERNAL, f"Unexpected boundary {external ^ EXTERNAL}")
    selected = [item for names in GROUPS.values() for item in names]
    require(len(selected) == len(fns) and set(selected) == set(fns), "WP selection differs from C")
    modules = [Extract(name, fns) for name in sorted(fns)]
    by_name = {e.name: e for e in modules}
    reachable, todo = set(), ["attempt"]
    while todo:
        name = todo.pop()
        if name in by_name and name not in reachable:
            reachable.add(name)
            todo.extend(direct(n) for n in walk(by_name[name].tree) if kind(n) == "CallExpr")
    inside = sum((by_name[name].releases for name in reachable), Counter())
    require(inside == Counter({"attempt.buffers_complete": 1}), "Changed trial event policy")
    # Only the final return selects on full. Both possible nonfatal
    # outcomes take its true arm. The selected status remains private here.
    ret = children(by_name["attempt"].tree)[-1]
    require(kind(ret) == "ReturnStmt", "Trial exit")
    choice, = children(ret)
    require(kind(choice) == "ConditionalOperator", "Trial selector")
    selector, good, error = children(choice)
    require(root(selector)["referencedDecl"]["name"] == "full"
            and kind(good) == "CStyleCastExpr"
            and root(children(good)[0])["referencedDecl"]["name"] == "ok"
            and root(error)["referencedDecl"]["name"] == "LP_ERROR", "Trial result")
    return modules, reachable


def generate(clang, mode):
    modules, reachable = extract(clang, mode)
    stats = sum((e.stats for e in modules), Counter())
    events = sum((e.releases for e in modules), Counter())
    expected = Counter({
        "attempt.buffers_complete": 1, "decode.zero_magnitude": 1,
        "decode.response_sign": 2, "decode.outside_interval": 1,
        "decode.nonzero_carry": 1, "lp_sign.comparison": 1, "lp_sign.encode_status": 1,
        "lp_sign.attempt_status": 1, "lp_new.expand_key_status": 1,
    })
    require(events == expected, "Changed release policy")
    require((stats["call"], stats["loop"], stats["index"]) == (123, 45, 103),
            "Changed control or addressing coverage")
    require(stats["if"] + 2 == 33 and stats["short"] + 1 == 35 and stats["select"] + 3 == 7,
            "Changed decision coverage")
    text = ["import SourceFlow", "", "-- Generated by verification/flow.py for modes 44 and 65.",
            "namespace LatticePost.SourceFlow", "set_option maxRecDepth 4096",
            "set_option maxHeartbeats 4000000", ""]
    text.extend(e.certificate() for e in modules)
    text.extend(["def sites : List Certificate := [" + ", ".join("site_" + e.name for e in modules)
                 + "]", "theorem allChecked : ∀ c ∈ sites, checked c = true := by",
                 "  intro c hc", "  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at hc",
                 "  rcases hc with " + " | ".join("rfl" for _ in modules)])
    text.extend("  · exact safe_" + e.name for e in modules)
    text.extend(["", "theorem sourcePrefixes (c : Certificate) (hc : c ∈ sites)",
                 "    (p : Program) (cover : covered c p) (fuel pc : Nat)",
                 "    (events a b x y : Store) (same : Agree c x y) :",
                 "    run p events a fuel pc x = run p events b fuel pc y :=",
                 "  equalTraces c (allChecked c hc) p cover fuel pc events a b x y same",
                 "", "#print axioms allChecked", "#print axioms sourcePrefixes",
                 "end LatticePost.SourceFlow", ""])
    print(mode, len(modules), "functions", len(EXTERNAL), "externals",
          sum(len(m.rules) for m in modules), "rules", dict(stats))
    print("Conditional decisions", dict(events))
    print("Within one attempt", len(reachable), "functions including the final selector")
    return "\n".join(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--clang", default="clang")
    args = ap.parse_args()
    for file, pin in PINS.items():
        require(sha256((ROOT / "reference" / file).read_bytes()).hexdigest() == pin, file)
    text = generate(args.clang, 44)
    require(text == generate(args.clang, 65), "Different flow graphs")
    if args.write:
        TARGET.write_text(text)
    else:
        require(TARGET.read_text() == text, "Review and regenerate the site rules")


if __name__ == "__main__":
    main()
