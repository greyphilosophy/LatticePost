/* Arithmetic bridge. Theorems checked separately in WordFacts.lean. */
/*@ axiomatic LowBits {
    axiom offset_bound: \forall integer x; 0 <= x ==> (7 & x) == x%8;
    axiom mask_bound: \forall integer x, y; 0 <= x && 0 <= y ==> 0 <= (x&y) <= x && (x&y) <= y;
    axiom shift20: \forall integer b; 1 <= b <= 20 ==> 1 <= (1 << b) <= 1048576;
    axiom shr_nat: \forall integer x, b; 0 <= x && 0 <= b ==> 0 <= (x >> b);
} */
