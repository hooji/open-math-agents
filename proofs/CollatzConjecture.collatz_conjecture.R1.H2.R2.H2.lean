import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Step H2 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2
-- Credit: @hooji

/-!
Two facts about powers and a Farey argument.

`50508 / 31867 < log 3 / log 2`, and `24727 / 15601` is its neighbour in the Farey sense:
`24727 * 31867 - 50508 * 15601 = 1`. A fraction `e / o` strictly between the two has `o ≥ 31867 + 15601`.
So for `o < 47468` with `3 ^ o < 2 ^ e` we get `e / o ≥ 24727 / 15601`, and the claim follows from the
single inequality `(3 + 1 / 301989888) ^ 15601 < 2 ^ 24727`.
-/

namespace CA

/-- `2 ^ 50508 < 3 ^ 31867`, that is `50508 / 31867 < log 3 / log 2`. -/
theorem low : (2 : ℕ) ^ 50508 < 3 ^ 31867 := by decide +kernel

/-- `(3 * 301989888 + 1) ^ 15601 < 2 ^ 24727 * 301989888 ^ 15601`. -/
theorem top : (905969665 : ℕ) ^ 15601 < 2 ^ 24727 * 301989888 ^ 15601 := by decide +kernel

/-- `3 ^ o < 2 ^ e` forces `e / o > 50508 / 31867`. -/
lemma ratio_gt (o e : ℕ) (ho : 0 < o) (h : 3 ^ o < 2 ^ e) : 50508 * o < 31867 * e := by
  have a : ((2 : ℕ) ^ 50508) ^ o < (3 ^ 31867) ^ o := Nat.pow_lt_pow_left low (by omega)
  have b : ((3 : ℕ) ^ o) ^ 31867 < (2 ^ e) ^ 31867 := Nat.pow_lt_pow_left h (by omega)
  have c : (2 : ℕ) ^ (50508 * o) < 2 ^ (e * 31867) := by
    calc (2 : ℕ) ^ (50508 * o) = (2 ^ 50508) ^ o := by rw [pow_mul]
      _ < (3 ^ 31867) ^ o := a
      _ = (3 ^ o) ^ 31867 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ e) ^ 31867 := b
      _ = 2 ^ (e * 31867) := by rw [pow_mul]
  have d := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp c
  omega

end CA

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H2 := by
  intro o e ho hlt h
  have h1 := CA.ratio_gt o e ho h
  have h2 : 24727 * o ≤ 15601 * e := by omega
  have key : ((905969665 : ℕ) ^ o) ^ 15601 < (2 ^ e * 301989888 ^ o) ^ 15601 := by
    calc ((905969665 : ℕ) ^ o) ^ 15601 = (905969665 ^ 15601) ^ o := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ 24727 * 301989888 ^ 15601) ^ o := Nat.pow_lt_pow_left CA.top (by omega)
      _ = 2 ^ (24727 * o) * (301989888 ^ o) ^ 15601 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 15601 o]
      _ ≤ 2 ^ (15601 * e) * (301989888 ^ o) ^ 15601 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h2)
      _ = (2 ^ e * 301989888 ^ o) ^ 15601 := by
          rw [mul_pow, ← pow_mul (2 : ℕ) e 15601, mul_comm e 15601]
  exact (Nat.pow_lt_pow_iff_left (by omega)).mp key
