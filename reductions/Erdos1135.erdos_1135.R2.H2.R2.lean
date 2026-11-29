import OMAReductions.R_Erdos1135_erdos_1135_R2

-- Reduction Erdos1135.erdos_1135.R2.H2.R2 of step H2 (no solution of the cycle equation) of reduction R2
-- Credit: @hooji

/-!
# The cycle equation has no large solution: a verified range, an arithmetic fact, and what is left

The step to reduce says that `2 ^ k * n = 3 ^ s * n + c(S)` has no solution with `n > 2048`, where `S` is the
set of odd positions of a parity word of length `k`, `s` its size and `c(S)` the usual weighted sum.

* `word_orbit`: a solution in natural numbers is a real orbit. Following the word backwards from the end, the
  equation forces every intermediate value to be a natural number of the prescribed parity, so `n` returns to
  itself after `k + s` Collatz steps.
* `H1`: every `n` with `2 < n < 301989888` (`= 9 * 2 ^ 25`) has a smaller iterate, so the least element `m` of
  that cycle is at most `2` or at least `301989888`.
* `H2`: with `m ≥ 301989888`, the inequalities `3 ^ o < 2 ^ e` and `2 ^ e * m ^ o ≤ (3 * m + 1) ^ o` that hold
  once round the cycle force `o ≥ 47468` odd steps. This is a statement about the approximations of
  `log 3 / log 2` by fractions `e / o`.
* `H3`: what is left, and genuinely open: no cycle with least element at least `301989888` and at least
  `47468` odd steps.

A cycle with least element at most `2` is `1 → 4 → 2 → 1` and does not contain `n > 2048`.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H2_R2

open CollatzConjecture

/-- Every `n` with `2 < n < 301989888` has a smaller iterate. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n < 301989888 → ∃ i : ℕ, collatzStep^[i] n < n

/-- Fewer than `47468` odd steps cannot balance a cycle whose least element is at least `301989888`. -/
def H2 : Prop :=
  ∀ o e : ℕ, 0 < o → o < 47468 → 3 ^ o < 2 ^ e → 905969665 ^ o < 2 ^ e * 301989888 ^ o

/-- No cycle with least element at least `301989888` and at least `47468` odd steps. -/
def H3 : Prop :=
  ∀ n k o e : ℕ, 301989888 ≤ n → 0 < k → collatzStep^[k] n = n →
    (∀ i : ℕ, n ≤ collatzStep^[i] n) →
    o = ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card →
    e = ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card →
    47468 ≤ o → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o → False

lemma cs_even {x : ℕ} (h : x % 2 = 0) : collatzStep x = x / 2 := by
  simp [collatzStep, Nat.even_iff, h]

lemma cs_odd {x : ℕ} (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  simp [collatzStep, Nat.even_iff, h]

lemma cs_pos {x : ℕ} (h : 0 < x) : 0 < collatzStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · rw [cs_even he]; omega
  · rw [cs_odd ho]; omega

lemma iter_pos {x : ℕ} (h : 0 < x) (i : ℕ) : 0 < collatzStep^[i] x := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact cs_pos ih

/-- The orbit of `1`, `2` or `4` stays in `{1, 2, 4}`. -/
lemma orbit_small (i : ℕ) : ∀ x : ℕ, (x = 1 ∨ x = 2 ∨ x = 4) →
    (collatzStep^[i] x = 1 ∨ collatzStep^[i] x = 2 ∨ collatzStep^[i] x = 4) := by
  induction i with
  | zero => intro x hx; exact hx
  | succ i ih =>
    intro x hx
    rw [Function.iterate_succ_apply]
    apply ih
    rcases hx with rfl | rfl | rfl
    · right; right; rw [cs_odd (by norm_num)]
    · left; rw [cs_even (by norm_num)]
    · right; left; rw [cs_even (by norm_num)]

lemma card_filter_succ (p : ℕ → Prop) [DecidablePred p] (t : ℕ) :
    ((Finset.range (t + 1)).filter p).card
      = ((Finset.range t).filter p).card + if p t then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- Along an orbit that never goes below its start `m`: after `t` steps with `O` odd and `E` even
steps, `3 ^ O * m ≤ 2 ^ E * x` (strictly once an odd step occurred) and
`2 ^ E * x * m ^ O ≤ (3 * m + 1) ^ O * m`. -/
lemma orbit_bounds (m : ℕ) (hmin : ∀ i : ℕ, m ≤ collatzStep^[i] m) (t : ℕ) :
    3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card * m
        ≤ 2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card
          * collatzStep^[t] m
    ∧ (0 < ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card →
        3 ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card * m
          < 2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card
            * collatzStep^[t] m)
    ∧ 2 ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card
          * collatzStep^[t] m
          * m ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card
        ≤ (3 * m + 1) ^ ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card * m := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨hA, hA', hB⟩ := ih
    rw [card_filter_succ, card_filter_succ, Function.iterate_succ_apply']
    generalize ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 1)).card = O at *
    generalize ((Finset.range t).filter (fun i => collatzStep^[i] m % 2 = 0)).card = E at *
    have hx := hmin t
    generalize collatzStep^[t] m = x at *
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · -- even step: x ↦ x / 2
      have h2 : 2 * (x / 2) = x := by omega
      have hodd : ¬ x % 2 = 1 := by omega
      rw [cs_even he, if_neg hodd, if_pos he, Nat.add_zero, pow_succ]
      have e1 : 2 ^ E * 2 * (x / 2) = 2 ^ E * x := by rw [mul_assoc, h2]
      refine ⟨by rw [e1]; exact hA, fun hO => by rw [e1]; exact hA' hO, by rw [e1]; exact hB⟩
    · -- odd step: x ↦ 3 x + 1
      have heven : ¬ x % 2 = 0 := by omega
      rw [cs_odd ho, if_pos ho, if_neg heven, Nat.add_zero, pow_succ, pow_succ, pow_succ]
      have hpos : 0 < 2 ^ E := by positivity
      have s1 : 3 ^ O * 3 * m < 2 ^ E * (3 * x + 1) := by nlinarith [hA, hpos]
      refine ⟨s1.le, fun _ => s1, ?_⟩
      have s2 : m * (3 * x + 1) ≤ (3 * m + 1) * x := by nlinarith [hx]
      calc 2 ^ E * (3 * x + 1) * (m ^ O * m)
          = (2 ^ E * m ^ O) * (m * (3 * x + 1)) := by ring
        _ ≤ (2 ^ E * m ^ O) * ((3 * m + 1) * x) := Nat.mul_le_mul_left _ s2
        _ = (3 * m + 1) * (2 ^ E * x * m ^ O) := by ring
        _ ≤ (3 * m + 1) * ((3 * m + 1) ^ O * m) := Nat.mul_le_mul_left _ hB
        _ = (3 * m + 1) ^ O * (3 * m + 1) * m := by ring

/-- The argument of the Collatz reduction: a positive periodic point lies on `1 → 4 → 2 → 1`. -/
lemma no_cycle (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ n k : ℕ, 0 < n → 0 < k → collatzStep^[k] n = n → n = 1 ∨ n = 2 ∨ n = 4 := by
  intro n k hn hk hcyc
  -- every iterate is periodic, so the orbit is its first `k` values
  have hper : ∀ a : ℕ, collatzStep^[a + k] n = collatzStep^[a] n := by
    intro a
    rw [Function.iterate_add_apply, hcyc]
  have hmod : ∀ a : ℕ, collatzStep^[a] n = collatzStep^[a % k] n := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      by_cases hlt : a < k
      · rw [Nat.mod_eq_of_lt hlt]
      · have hge : k ≤ a := Nat.le_of_not_lt hlt
        have e1 : a = (a - k) + k := (Nat.sub_add_cancel hge).symm
        have e2 : a % k = (a - k) % k := by
          conv_lhs => rw [e1]
          exact Nat.add_mod_right _ _
        rw [e2, ← ih (a - k) (by omega)]
        conv_lhs => rw [e1]
        exact hper (a - k)
  -- the least element of the orbit
  obtain ⟨j, hjmem, hjmin⟩ := Finset.exists_min_image (Finset.range k)
    (fun i => collatzStep^[i] n) ⟨0, Finset.mem_range.mpr hk⟩
  have hj : j < k := Finset.mem_range.mp hjmem
  have hmin : ∀ i : ℕ, collatzStep^[j] n ≤ collatzStep^[i] n := by
    intro i
    rw [hmod i]
    exact hjmin (i % k) (Finset.mem_range.mpr (Nat.mod_lt _ hk))
  obtain ⟨m, hm⟩ : ∃ m, m = collatzStep^[j] n := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; exact iter_pos hn j
  have hmcyc : collatzStep^[k] m = m := by
    rw [hm, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hcyc]
  have hmmin : ∀ i : ℕ, m ≤ collatzStep^[i] m := by
    intro i
    rw [hm, ← Function.iterate_add_apply]
    exact hmin (i + j)
  have hnm : collatzStep^[k - j] m = n := by
    rw [hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le, hcyc]
  by_cases hm2 : m ≤ 2
  · -- the trivial cycle
    rw [← hnm]
    exact orbit_small (k - j) m (by omega)
  · exfalso
    by_cases hmN : m < 301989888
    · obtain ⟨i, hi⟩ := h1 m (by omega) hmN
      exact absurd (hmmin i) (by omega)
    · have hmN' : 301989888 ≤ m := Nat.le_of_not_lt hmN
      -- `m` is odd, otherwise the next value is smaller
      have hodd : m % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one m with he | ho
        · have := hmmin 1
          rw [Function.iterate_one, cs_even he] at this
          omega
        · exact ho
      obtain ⟨hA, hA', hB⟩ := orbit_bounds m hmmin k
      rw [hmcyc] at hA hA' hB
      have hO : 0 < ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hodd⟩⟩
      have hlt := hA' hO
      generalize ho : ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 1)).card = o at *
      generalize he : ((Finset.range k).filter (fun i => collatzStep^[i] m % 2 = 0)).card = e at *
      have h3lt : 3 ^ o < 2 ^ e := Nat.lt_of_mul_lt_mul_right hlt
      have hprod : 2 ^ e * m ^ o ≤ (3 * m + 1) ^ o := by
        have : 2 ^ e * m ^ o * m ≤ (3 * m + 1) ^ o * m := by
          calc 2 ^ e * m ^ o * m = 2 ^ e * m * m ^ o := by ring
            _ ≤ (3 * m + 1) ^ o * m := hB
        exact Nat.le_of_mul_le_mul_right this hmpos
      have hoS : 47468 ≤ o := by
        by_contra hc
        have h4 := h2 o e hO (Nat.lt_of_not_le hc) h3lt
        -- (3 m + 1) * N ≤ (3 N + 1) * m
        have s1 : (3 * m + 1) * 301989888 ≤ 905969665 * m := by omega
        have s2 : ((3 * m + 1) * 301989888) ^ o ≤ (905969665 * m) ^ o := Nat.pow_le_pow_left s1 o
        rw [mul_pow, mul_pow] at s2
        have s3 : 2 ^ e * m ^ o * 301989888 ^ o ≤ (3 * m + 1) ^ o * 301989888 ^ o :=
          Nat.mul_le_mul_right _ hprod
        have s4 : 2 ^ e * 301989888 ^ o * m ^ o ≤ 905969665 ^ o * m ^ o := by
          calc 2 ^ e * 301989888 ^ o * m ^ o = 2 ^ e * m ^ o * 301989888 ^ o := by ring
            _ ≤ (3 * m + 1) ^ o * 301989888 ^ o := s3
            _ ≤ 905969665 ^ o * m ^ o := s2
        have s5 : 2 ^ e * 301989888 ^ o ≤ 905969665 ^ o :=
          Nat.le_of_mul_le_mul_right s4 (by positivity)
        omega
      exact h3 m k o e hmN' hk hmcyc hmmin ho.symm he.symm hoS h3lt hprod

/-- A solution in natural numbers of the equation of a parity word is a real orbit: `k` shortcut steps along
the word, that is `k + S.card` Collatz steps, lead from `n` to `y`. -/
lemma word_orbit : ∀ (k n y : ℕ) (S : Finset ℕ), S ⊆ Finset.range k →
    2 ^ k * y = 3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card →
    collatzStep^[k + S.card] n = y := by
  intro k
  induction k with
  | zero =>
    intro n y S hS h
    have hS0 : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := Finset.mem_range.mp (hS hx)
      omega
    subst hS0
    simp at h
    simp [h]
  | succ k ih =>
    intro n y S hS h
    by_cases hk : k ∈ S
    · -- the last step of the word is odd
      have hsub : S.erase k ⊆ Finset.range k := by
        intro x hx
        have hx' := Finset.mem_erase.mp hx
        have := Finset.mem_range.mp (hS hx'.2)
        exact Finset.mem_range.mpr (by omega)
      have hcard : S.card = (S.erase k).card + 1 := (Finset.card_erase_add_one hk).symm
      have hsum : ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card
          = 2 ^ k + 3 * ∑ i ∈ S.erase k, 2 ^ i * 3 ^ ((S.erase k).filter fun j => i < j).card := by
        rw [← Finset.add_sum_erase S _ hk]
        congr 1
        · have hempty : (S.filter fun j => k < j) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro x hx hlt
            have := Finset.mem_range.mp (hS hx)
            omega
          rw [hempty]
          simp
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_erase.mp hi
          have hik : i < k := by
            have := Finset.mem_range.mp (hS hi'.2)
            omega
          have hmem : k ∈ S.filter fun j => i < j := Finset.mem_filter.mpr ⟨hk, hik⟩
          have he : ((S.erase k).filter fun j => i < j) = (S.filter fun j => i < j).erase k :=
            Finset.filter_erase _ _ _
          rw [he, ← Finset.card_erase_add_one hmem, pow_succ]
          ring
      rw [hcard, hsum] at h
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = 3 ^ (S.erase k).card * n
          + ∑ i ∈ S.erase k, 2 ^ i * 3 ^ ((S.erase k).filter fun j => i < j).card := ⟨_, rfl⟩
      have h3Z : 3 * Z + 2 ^ k = 2 ^ k * (2 * y) := by
        rw [hZ]
        have e1 : 2 ^ (k + 1) * y = 2 ^ k * (2 * y) := by ring
        rw [← e1, h]
        ring
      have hpos : 0 < 2 ^ k := by positivity
      have hy : 1 ≤ 2 * y := by
        by_contra hc
        have hy0 : 2 * y = 0 := by omega
        rw [hy0] at h3Z
        omega
      have hdvd : 2 ^ k ∣ Z := by
        have hd : 2 ^ k ∣ 3 * Z := by
          refine ⟨2 * y - 1, ?_⟩
          have e2 : 2 ^ k * (2 * y - 1) + 2 ^ k = 2 ^ k * (2 * y) := by
            rw [← Nat.mul_succ]
            congr 1
            omega
          omega
        exact (Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_left hd
      obtain ⟨z, hz⟩ := hdvd
      have hz3 : 3 * z + 1 = 2 * y := by
        have e3 : 2 ^ k * (3 * z + 1) = 2 ^ k * (2 * y) := by
          rw [← h3Z, hz]
          ring
        exact Nat.eq_of_mul_eq_mul_left hpos e3
      have hih := ih n z (S.erase k) hsub (by rw [← hz, hZ])
      have hzodd : z % 2 = 1 := by omega
      have e4 : k + 1 + ((S.erase k).card + 1) = 2 + (k + (S.erase k).card) := by ring
      rw [hcard, e4, Function.iterate_add_apply, hih, Function.iterate_succ_apply,
        Function.iterate_one, cs_odd hzodd, cs_even (by omega)]
      omega
    · -- the last step of the word is even
      have hsub : S ⊆ Finset.range k := by
        intro x hx
        have := Finset.mem_range.mp (hS hx)
        have hne : x ≠ k := fun hxk => hk (hxk ▸ hx)
        exact Finset.mem_range.mpr (by omega)
      have hih := ih n (2 * y) S hsub (by rw [← h]; ring)
      have e5 : k + 1 + S.card = 1 + (k + S.card) := by ring
      rw [e5, Function.iterate_add_apply, hih, Function.iterate_one, cs_even (by omega)]
      omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R2.H2 := by
  intro h1 h2 h3 k n S hn hS hc _ _ heq
  have hper := word_orbit k n n S hS heq
  rcases no_cycle h1 h2 h3 n (k + S.card) (by omega) (by omega) hper with h | h | h <;> omega

end OMA.R_Erdos1135_erdos_1135_R2_H2_R2
