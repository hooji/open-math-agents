import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Step H2 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2
-- Credit: @hooji

/-!
Two facts about powers and a Farey argument.

`1054 / 665 < log 3 / log 2`, and `18403 / 11611` is its neighbour in the Farey sense:
`18403 * 665 - 1054 * 11611 = 1`. A fraction `e / o` strictly between the two has `o ≥ 665 + 11611`.
So for `o < 12276` with `3 ^ o < 2 ^ e` we get `e / o ≥ 18403 / 11611`, and the claim follows from the
single inequality `(3 + 2 ^ (-24)) ^ 11611 < 2 ^ 18403`.
-/

namespace CA

/-- `2 ^ 1054 < 3 ^ 665`, that is `1054 / 665 < log 3 / log 2`. -/
theorem low : (2 : ℕ) ^ 1054 < 3 ^ 665 := by decide +kernel

/-- `(3 * 2 ^ 24 + 1) ^ 11611 < 2 ^ 18403 * (2 ^ 24) ^ 11611`. -/
theorem top : (50331649 : ℕ) ^ 11611 < 2 ^ 18403 * 16777216 ^ 11611 := by decide +kernel

/-- `3 ^ o < 2 ^ e` forces `e / o > 1054 / 665`. -/
lemma ratio_gt (o e : ℕ) (ho : 0 < o) (h : 3 ^ o < 2 ^ e) : 1054 * o < 665 * e := by
  have a : ((2 : ℕ) ^ 1054) ^ o < (3 ^ 665) ^ o := Nat.pow_lt_pow_left low (by omega)
  have b : ((3 : ℕ) ^ o) ^ 665 < (2 ^ e) ^ 665 := Nat.pow_lt_pow_left h (by omega)
  have c : (2 : ℕ) ^ (1054 * o) < 2 ^ (e * 665) := by
    calc (2 : ℕ) ^ (1054 * o) = (2 ^ 1054) ^ o := by rw [pow_mul]
      _ < (3 ^ 665) ^ o := a
      _ = (3 ^ o) ^ 665 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ e) ^ 665 := b
      _ = 2 ^ (e * 665) := by rw [pow_mul]
  have d := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp c
  omega

end CA

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro o e ho hlt h
  have h1 := CA.ratio_gt o e ho h
  have h2 : 18403 * o ≤ 11611 * e := by omega
  have key : ((50331649 : ℕ) ^ o) ^ 11611 < (2 ^ e * 16777216 ^ o) ^ 11611 := by
    calc ((50331649 : ℕ) ^ o) ^ 11611 = (50331649 ^ 11611) ^ o := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 18403 * 16777216 ^ 11611) ^ o := Nat.pow_lt_pow_left CA.top (by omega)
      _ = 2 ^ (18403 * o) * (16777216 ^ o) ^ 11611 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 11611 o]
      _ ≤ 2 ^ (11611 * e) * (16777216 ^ o) ^ 11611 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h2)
      _ = (2 ^ e * 16777216 ^ o) ^ 11611 := by
          rw [mul_pow, ← pow_mul (2 : ℕ) e 11611, mul_comm e 11611]
  exact (Nat.pow_lt_pow_iff_left (by omega)).mp key
