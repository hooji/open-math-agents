import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1

-- Reduction CollatzConjecture.collatz_conjecture.R1.H2.R2 of step H2 (no nontrivial cycles) of reduction R1
-- Credit: @hooji

/-!
# No nontrivial Collatz cycle: a verified range, an arithmetic fact, and what is left

Let `m` be the least element of a cycle of the Collatz map, with `o` odd and `e` even steps per period.

* `H1`: every `n` with `2 < n < 301989888` (`= 9 * 2 ^ 25`) has a smaller iterate. So `m ≤ 2` (the cycle is
  `1 → 4 → 2 → 1`) or `m ≥ 301989888`.
* Going once round the cycle multiplies by `3 ^ o / 2 ^ e` times a factor of at most `(1 + 1 / (3 m)) ^ o`,
  so `3 ^ o < 2 ^ e` and `2 ^ e * m ^ o ≤ (3 * m + 1) ^ o` (proved in `main`).
* `H2`: with `m ≥ 301989888` those two inequalities force `o ≥ 47468`. This is a statement about the
  approximations of `log 3 / log 2` by fractions `e / o`: the last one excluded is `24727 / 15601`, and
  `75235 / 47468` is the first that is not.
* `H3`: what is left, and genuinely open: no cycle with least element at least `301989888` and at least
  `47468` odd steps (hence at least `122703` steps in all).
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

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

theorem main : H1 → H2 → H3 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H2 := by
  intro h1 h2 h3 n k hn hk hcyc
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

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2
