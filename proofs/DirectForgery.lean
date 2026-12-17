import CompileStrategy

/-! Average the direct solver over independent strategy coins, the uniform
    six-column block and the signer's padded tapes. The sampled expansion
    table is present only in the seed game. -/
namespace LatticePost.Direct
open Classical PointMass ClassicalGame Transform Bounds Forgery Fork Fork.Ideal
noncomputable section
set_option exponentiation.threshold 30000

variable {q s f n l : Nat}

structure Instance (q s f : Nat) where
  r : Restricted q s f
  a : Matrix
  b : Relation
  cs : Coins

def casesFor (rs : List (Restricted q s f)) : List (Instance q s f) :=
  rs.flatMap fun r => blocks.xs.flatMap fun ab =>
    (tapesFor s).map fun cs => ⟨r,ab.1,ab.2,cs⟩

def gamesFor (fs : Space Map49 n) (rs : List (Restricted q s f)) :=
  rs.flatMap fun r => fs.xs.map (game r)

def seedWins (fs : Space Map49 n) (i : Instance q s f) :=
  Bridge.count tables fs Bridge.empty
    (Bridge.project (judge i.a i.b) (solver i.r i.a i.b i.cs))

def polyWins (js : Space J l) (i : Instance q s f) :=
  Bridge.directCount (judge i.a i.b) seeds outputs label js (solver i.r i.a i.b i.cs)

/-- For each fixed matrix, strategy and tape, the old target count is
    the real side of the client comparison, summed over expansions. -/
theorem seedEq (fs : Space Map49 n) (i : Instance q s f) :
    seedWins fs i = total fs.xs (fun g => wins i.a i.b (game i.r g).challenge
        (fixedReader (game i.r g) i.a i.b i.cs)) := by
  rw [seedWins,Bridge.count,commute]
  apply eqSum
  intro g
  apply eqSum
  intro h
  exact solverEq _ _ _ _ _ _

theorem targetEq (fs : Space Map49 n) (rs : List (Restricted q s f)) :
    total (gamesFor fs rs) targetCount = total (casesFor rs) (seedWins fs) := by
  rw [casesFor,gamesFor,sumFlat,sumFlat]
  apply eqSum
  intro r
  rw [sumMap,sumFlat]
  simp only [targetCount,bridge]
  rw [commute fs.xs]
  apply eqSum
  intro ab
  rw [commute fs.xs,sumMap]
  apply eqSum
  intro cs
  exact (seedEq fs ⟨r,ab.1,ab.2,cs⟩).symm

theorem sizes (fs : Space Map49 n) (rs : List (Restricted q s f)) :
    Forgery.trials (gamesFor fs rs) * 8380417^1536 =
      (casesFor rs).length * (tableCount*n) * 9^2816 := by
  rw [Fork.commonSize,settingsSize]
  simp only [gamesFor,casesFor,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,tapesFor,rollSize,tapes,fs.size]
  have e (r n b t k w : Nat) :
      r*n*(b*t)*k*w = r*(b*t)*(k*n)*w := by ac_rfl
  exact e _ _ _ _ _ _

def V (q f l : Nat) := Bridge.volume M D (q+1) f * l

theorem volumePos (q f : Nat) (pos : 0 < l) : 0 < V q f l := by
  have d := Nat.pos_of_mul_pos_right
    (Nat.lt_of_le_of_lt (Nat.zero_le _) parameters.2.2.1)
  exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (by decide +kernel : 0 < M) d))
    (Nat.pow_pos d)) pos

theorem replaceTarget (fs : Space Map49 n) (js : Space J l) (rs : List (Restricted q s f)) :
    total (gamesFor fs rs) targetCount * V q f l * M ≤
      tableCount*n * (total (casesFor rs) (polyWins js)*M +
        (casesFor rs).length * (V q f l * Bridge.loss (q+1) f)) := by
  have one (i : Instance q s f) :
      seedWins fs i * V q f l * M ≤ tableCount*n *
        (polyWins js i * M + V q f l * Bridge.loss (q+1) f) :=
    Bridge.switchTables (judge i.a i.b) seeds outputs label injective js tables fs
      (solver i.r i.a i.b i.cs)
  have h := monotone (casesFor rs) one
  rw [targetEq,Nat.mul_left_comm (casesFor rs).length (V q f l)]
  simpa only [← scaleL,plus,constant,← scale] using h

private theorem substitute {actual alt seed direct W size c h a t v m loss : Nat}
    (orig : actual*c ≤ (alt + seed*W)*c + size*h)
    (new : seed*v*m ≤ a*(direct*m+t*(v*loss))) :
    actual*c*v*m ≤ (alt*c+size*h)*v*m + a*(direct*m+t*(v*loss))*W*c := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ orig))
  apply Nat.le_trans _ (Nat.add_le_add_left
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_right W new)) _)
  simp only [Nat.add_mul]
  exact Nat.le_of_eq (by ac_rfl)

theorem positive (fs : Space Map49 n) (rs : List (Restricted q s f))
    (nf : 0 < n) (nr : 0 < rs.length) : 0 < (gamesFor fs rs).length := by
  simp only [gamesFor,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate_nat,fs.size]
  exact Nat.mul_pos nr nf

/-- The direct Section 7 bound. Divide by size * 2^2303 * V * M.
    The polynomial solver has denominator L * V. The expansion loss
    is loss(Q,f)/M. Neither a replay nor a kernel solver occurs here. -/
theorem directForgery (fs : Space Map49 n) (js : Space J l) (rs : List (Restricted q s f))
    (nf : 0 < n) (nj : 0 < l) (nr : 0 < rs.length) :
    let gs := gamesFor fs rs
    let L := (casesFor rs).length
    let size := L * (tableCount*n) * 9^2816
    0 < size ∧ 0 < V q f l ∧
    total gs honestCount * 8380417^1536 * 2^2303 * V q f l * M ≤
      ((advantage gs + total gs collisionCount * 9^2816) * 2^2303 +
        size * charge (q+1) (512*s)) * V q f l * M +
      tableCount*n * (total (casesFor rs) (polyWins js)*M +
        L * (V q f l * Bridge.loss (q+1) f)) * 9^2816 * 2^2303 := by
  have pos := positive fs rs nf nr
  have h := numericalForgery (gamesFor fs rs) pos
  have p := (classicalForgery (gamesFor fs rs) pos).1
  rw [sizes] at h p
  exact ⟨p,volumePos q f nj,substitute h (replaceTarget fs js rs)⟩

#print axioms seedEq
#print axioms targetEq
#print axioms sizes
#print axioms volumePos
#print axioms replaceTarget
#print axioms directForgery

end
end LatticePost.Direct
