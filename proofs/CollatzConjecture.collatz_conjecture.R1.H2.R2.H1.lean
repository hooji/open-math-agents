import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Step H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2
-- Credit: @hooji

/-!
Every `n` with `2 < n < 2 ^ 24` has a smaller Collatz iterate.

Even `n` and `n = 1 mod 4` drop within three steps. The `2 ^ 22` numbers `n = 3 mod 4` are checked by the
kernel in 1024 batches of 4096. A batch is one natural number holding 4096 values in 64-bit lanes; the
shortcut map `x ↦ x / 2` or `(3 x + 1) / 2` is applied to all lanes at once with a few additions,
subtractions, multiplications, divisions and bitwise ANDs of big numbers, and a lane is set to zero once
its value is below its start. A batch is accepted when the whole number is zero. Namespace `CV` proves
that these operations do what is claimed lane by lane (`runR_sound`, `batch_sound`).
-/

namespace CV

open CollatzConjecture

/-- The shortcut map: `x / 2` on even `x`, `(3 x + 1) / 2` on odd `x`. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

lemma step_even {x : ℕ} (h : x % 2 = 0) : collatzStep x = x / 2 := by
  simp [collatzStep, Nat.even_iff, h]

lemma step_odd {x : ℕ} (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  simp [collatzStep, Nat.even_iff, h]

lemma T_is_iterate (x : ℕ) : ∃ j, collatzStep^[j] x = T x := by
  by_cases h : x % 2 = 0
  · exact ⟨1, by simp [T, h, step_even h]⟩
  · have h1 : x % 2 = 1 := by omega
    have h2 : (3 * x + 1) % 2 = 0 := by omega
    refine ⟨2, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_one, step_odd h1, step_even h2]
    simp [T, h]

lemma Titer_is_iterate (t x : ℕ) : ∃ j, collatzStep^[j] x = T^[t] x := by
  induction t generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := T_is_iterate x
    obtain ⟨i, hi⟩ := ih (T x)
    refine ⟨i + j, ?_⟩
    rw [Function.iterate_add_apply, hj, hi, Function.iterate_succ_apply]

lemma T_zero : T 0 = 0 := by simp [T]

lemma T_pos {x : ℕ} (h : 0 < x) : 0 < T x := by
  unfold T
  split_ifs <;> omega

lemma T_lt {x : ℕ} (h : x < 2 ^ 63) : T x < 2 ^ 64 := by
  unfold T
  split_ifs <;> omega

/-- lane base `2 ^ 64` -/
def B : ℕ := 18446744073709551616

lemma B_eq : B = 2 ^ 64 := by norm_num [B]

lemma B_pos : 0 < B := by norm_num [B]

/-- `L` lanes packed into one natural number, lane `i` holding `f i`. -/
def pack (f : ℕ → ℕ) (L : ℕ) : ℕ := ∑ i ∈ Finset.range L, f i * B ^ i

lemma pack_succ (f : ℕ → ℕ) (L : ℕ) : pack f (L + 1) = pack f L + f L * B ^ L := by
  simp [pack, Finset.sum_range_succ]

lemma pack_congr {f g : ℕ → ℕ} {L : ℕ} (h : ∀ i < L, f i = g i) : pack f L = pack g L :=
  Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.mp hi)])

lemma pack_add (f g : ℕ → ℕ) (L : ℕ) : pack f L + pack g L = pack (fun i => f i + g i) L := by
  simp [pack, ← Finset.sum_add_distrib, add_mul]

lemma pack_mul (f : ℕ → ℕ) (L c : ℕ) : pack f L * c = pack (fun i => f i * c) L := by
  simp only [pack, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma pack_sub {f g : ℕ → ℕ} {L : ℕ} (h : ∀ i < L, g i ≤ f i) :
    pack f L - pack g L = pack (fun i => f i - g i) L := by
  have key : pack (fun i => f i - g i) L + pack g L = pack f L := by
    rw [pack_add]
    exact pack_congr (fun i hi => Nat.sub_add_cancel (h i hi))
  omega

lemma pack_lt {f : ℕ → ℕ} {L : ℕ} (h : ∀ i < L, f i < B) : pack f L < B ^ L := by
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    rw [pack_succ, pow_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : f L + 1 ≤ B := h L (Nat.lt_succ_self L)
    have h3 : (f L + 1) * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ h2
    nlinarith [h1, h3]

lemma pack_div {f : ℕ → ℕ} {L d : ℕ} (hd : 0 < d) (h : ∀ i < L, d ∣ f i) :
    pack f L / d = pack (fun i => f i / d) L := by
  have key : pack f L = d * pack (fun i => f i / d) L := by
    rw [mul_comm, pack_mul]
    exact pack_congr (fun i hi => (Nat.div_mul_cancel (h i hi)).symm)
  rw [key, Nat.mul_div_cancel_left _ hd]

lemma pack_eq_zero {f : ℕ → ℕ} {L : ℕ} (h : pack f L = 0) : ∀ i < L, f i = 0 := by
  intro i hi
  have h1 := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_range.mpr hi)
  have h2 : B ^ i ≠ 0 := pow_ne_zero _ (by norm_num [B])
  exact (Nat.mul_eq_zero.mp h1).resolve_right h2

/-- AND acts separately on a low part below `2 ^ n` and the part above it. -/
lemma and_split (n a b c d : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (a + 2 ^ n * b) &&& (c + 2 ^ n * d) = (a &&& c) + 2 ^ n * (b &&& d) := by
  have hp : 0 < 2 ^ n := by positivity
  have h1 : ((a + 2 ^ n * b) &&& (c + 2 ^ n * d)) % 2 ^ n = a &&& c := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
  have h2 : ((a + 2 ^ n * b) &&& (c + 2 ^ n * d)) / 2 ^ n = b &&& d := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add]
  calc (a + 2 ^ n * b) &&& (c + 2 ^ n * d)
      = ((a + 2 ^ n * b) &&& (c + 2 ^ n * d)) % 2 ^ n
          + 2 ^ n * (((a + 2 ^ n * b) &&& (c + 2 ^ n * d)) / 2 ^ n) := (Nat.mod_add_div _ _).symm
    _ = (a &&& c) + 2 ^ n * (b &&& d) := by rw [h1, h2]

lemma pack_and {f g : ℕ → ℕ} {L : ℕ} (hf : ∀ i < L, f i < B) (hg : ∀ i < L, g i < B) :
    pack f L &&& pack g L = pack (fun i => f i &&& g i) L := by
  induction L with
  | zero => simp [pack]
  | succ L ih =>
    have hf' : ∀ i < L, f i < B := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hg' : ∀ i < L, g i < B := fun i hi => hg i (Nat.lt_succ_of_lt hi)
    have hB : B ^ L = 2 ^ (64 * L) := by rw [B_eq, ← pow_mul]
    have e1 := pack_lt hf'
    have e2 := pack_lt hg'
    rw [pack_succ, pack_succ, pack_succ, ← ih hf' hg', hB] at *
    rw [mul_comm (f L), mul_comm (g L), mul_comm (f L &&& g L)]
    exact and_split _ _ _ _ _ e1 e2


/-- bit 63 of a number below `2 ^ 64` -/
lemma and_high (d : ℕ) (hd : d < 18446744073709551616) :
    d &&& 9223372036854775808 = if 9223372036854775808 ≤ d then 9223372036854775808 else 0 := by
  have h := and_split 63 (d % 2 ^ 63) (d / 2 ^ 63) 0 1 (Nat.mod_lt _ (by positivity)) (by positivity)
  rw [Nat.mod_add_div] at h
  norm_num at h
  rw [h]
  split_ifs with hc <;> omega

/-- one shortcut step computed with the operations used on packed lanes -/
lemma lane_step (x : ℕ) (hx : x < 9223372036854775808) :
    (x - (x &&& 1)) / 2 + ((x + 1) &&& ((x &&& 1) * 18446744073709551615)) = T x := by
  rw [Nat.and_one_is_mod]
  unfold T
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h]
    simp
  · rw [h, Nat.one_mul, show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    simp
    omega

/-- keep `y` when it is still at least `n`, replace it by `0` once it is below -/
lemma lane_sel (y n : ℕ) (hy : y < 9223372036854775808) (hn : 0 < n)
    (hn' : n ≤ 9223372036854775808) :
    y &&& (((9223372036854775808 - ((n - 1 + 9223372036854775808 - y) &&& 9223372036854775808))
        / 9223372036854775808) * 18446744073709551615) = if y < n then 0 else y := by
  rw [and_high _ (by omega)]
  by_cases h : y < n
  · rw [if_pos (by omega), if_pos h]
    simp
  · rw [if_neg (by omega), if_neg h]
    norm_num
    rw [show (18446744073709551615 : ℕ) = 2 ^ 64 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

/-- one shortcut step on every lane -/
def stp (ones X : ℕ) : ℕ :=
  (X - (X &&& ones)) / 2 + ((X + ones) &&& ((X &&& ones) * 18446744073709551615))

lemma stp_pack (f : ℕ → ℕ) (L : ℕ) (hf : ∀ i < L, f i < 9223372036854775808) :
    stp (pack (fun _ => 1) L) (pack f L) = pack (fun i => T (f i)) L := by
  have hfB : ∀ i < L, f i < B := fun i hi => lt_trans (hf i hi) (by norm_num [B])
  have e1 : pack f L &&& pack (fun _ => 1) L = pack (fun i => f i &&& 1) L :=
    pack_and hfB (fun _ _ => by norm_num [B])
  have e2 : pack f L - pack (fun i => f i &&& 1) L = pack (fun i => f i - (f i &&& 1)) L :=
    pack_sub (fun i _ => Nat.and_le_left)
  have e3 : pack (fun i => f i - (f i &&& 1)) L / 2
      = pack (fun i => (f i - (f i &&& 1)) / 2) L :=
    pack_div (by norm_num) (fun i _ => by rw [Nat.and_one_is_mod]; omega)
  have e4 : pack f L + pack (fun _ => 1) L = pack (fun i => f i + 1) L := pack_add _ _ _
  have e5 : pack (fun i => f i &&& 1) L * 18446744073709551615
      = pack (fun i => (f i &&& 1) * 18446744073709551615) L := pack_mul _ _ _
  have e6 : pack (fun i => f i + 1) L &&& pack (fun i => (f i &&& 1) * 18446744073709551615) L
      = pack (fun i => (f i + 1) &&& ((f i &&& 1) * 18446744073709551615)) L :=
    pack_and (fun i hi => by have := hf i hi; simp only [B]; omega)
      (fun i _ => by
        rw [Nat.and_one_is_mod]
        have := Nat.mod_lt (f i) (by norm_num : 0 < 2)
        simp only [B]
        omega)
  unfold stp
  rw [e1, e2, e3, e4, e5, e6, pack_add]
  exact pack_congr (fun i hi => lane_step (f i) (hf i hi))

lemma T_le_two_mul (x : ℕ) : T x ≤ 2 * x := by
  unfold T
  split_ifs <;> omega

lemma Titer_zero (j : ℕ) : T^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, T_zero, ih]

lemma Titer_pos (j : ℕ) {x : ℕ} (h : 0 < x) : 0 < T^[j] x := by
  induction j generalizing x with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (T_pos h)

lemma Titer_le (j x : ℕ) : T^[j] x ≤ 2 ^ j * x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (T x)
    have h2 := T_le_two_mul x
    have h3 : 2 ^ j * T x ≤ 2 ^ j * (2 * x) := Nat.mul_le_mul_left _ h2
    calc T^[j] (T x) ≤ 2 ^ j * T x := h1
      _ ≤ 2 ^ j * (2 * x) := h3
      _ = 2 ^ (j + 1) * x := by ring

/-- `j` packed steps, as long as no lane can reach `2 ^ 63` on the way -/
lemma stp_iter_pack (j : ℕ) : ∀ (f : ℕ → ℕ) (L : ℕ),
    (∀ i < L, 2 ^ j * f i < 9223372036854775808) →
    (stp (pack (fun _ => 1) L))^[j] (pack f L) = pack (fun i => T^[j] (f i)) L := by
  induction j with
  | zero => intro f L _; rfl
  | succ j ih =>
    intro f L hf
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h1 : ∀ i < L, f i < 9223372036854775808 := by
      intro i hi
      have := hf i hi
      have h2 : 2 ^ (j + 1) * f i = 2 * (2 ^ j * f i) := by ring
      nlinarith [hp, Nat.zero_le (f i)]
    rw [Function.iterate_succ_apply, stp_pack f L h1]
    refine ih (fun i => T (f i)) L (fun i hi => ?_)
    have := hf i hi
    have h2 := T_le_two_mul (f i)
    have h3 : 2 ^ j * T (f i) ≤ 2 ^ j * (2 * f i) := Nat.mul_le_mul_left _ h2
    have h4 : 2 ^ j * (2 * f i) = 2 ^ (j + 1) * f i := by ring
    omega

/-- zero the lanes that are below their start; `NH` holds `start - 1 + 2 ^ 63` in every lane -/
def sel (high NH X : ℕ) : ℕ :=
  X &&& (((high - ((NH - X) &&& high)) / 9223372036854775808) * 18446744073709551615)

lemma sel_pack (y n : ℕ → ℕ) (L : ℕ) (hy : ∀ i < L, y i < 9223372036854775808)
    (hn : ∀ i < L, 0 < n i ∧ n i ≤ 9223372036854775808) :
    sel (pack (fun _ => 9223372036854775808) L)
        (pack (fun i => n i - 1 + 9223372036854775808) L) (pack y L)
      = pack (fun i => if y i < n i then 0 else y i) L := by
  have a2 : pack (fun i => n i - 1 + 9223372036854775808) L - pack y L
      = pack (fun i => n i - 1 + 9223372036854775808 - y i) L :=
    pack_sub (fun i hi => by have := hy i hi; omega)
  have a3 : pack (fun i => n i - 1 + 9223372036854775808 - y i) L
        &&& pack (fun _ => 9223372036854775808) L
      = pack (fun i => (n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808) L :=
    pack_and (fun i hi => by have := hn i hi; simp only [B]; omega)
      (fun _ _ => by norm_num [B])
  have a4 : pack (fun _ => 9223372036854775808) L
        - pack (fun i => (n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808) L
      = pack (fun i => 9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808)) L :=
    pack_sub (fun i _ => Nat.and_le_right)
  have a5 : pack (fun i => 9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808)) L
        / 9223372036854775808
      = pack (fun i => (9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808))
            / 9223372036854775808) L :=
    pack_div (by norm_num) (fun i hi => by
      have := hn i hi
      rw [and_high _ (by omega)]
      split_ifs <;> norm_num)
  have a6 : pack (fun i => (9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808))
            / 9223372036854775808) L * 18446744073709551615
      = pack (fun i => (9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808))
            / 9223372036854775808 * 18446744073709551615) L := pack_mul _ _ _
  have a7 : pack y L &&& pack (fun i => (9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808))
            / 9223372036854775808 * 18446744073709551615) L
      = pack (fun i => y i &&& ((9223372036854775808
          - ((n i - 1 + 9223372036854775808 - y i) &&& 9223372036854775808))
            / 9223372036854775808 * 18446744073709551615)) L :=
    pack_and (fun i hi => lt_trans (hy i hi) (by norm_num [B]))
      (fun i hi => by
        have := hn i hi
        rw [and_high _ (by omega)]
        split_ifs <;> norm_num [B])
  unfold sel
  rw [a2, a3, a4, a5, a6, a7]
  exact pack_congr (fun i hi => lane_sel (y i) (n i) (hy i hi) (hn i hi).1 (hn i hi).2)

/-- a lane with bits 55 to 63 clear is below `2 ^ 55` -/
lemma lt_of_and_guard (y : ℕ) (hy : y < 18446744073709551616)
    (h : y &&& 18410715276690587648 = 0) : y < 36028797018963968 := by
  have h1 := and_split 55 (y % 2 ^ 55) (y / 2 ^ 55) 0 511 (Nat.mod_lt _ (by positivity))
    (by positivity)
  rw [Nat.mod_add_div] at h1
  have h2 : y / 2 ^ 55 &&& 511 = y / 2 ^ 55 := by
    rw [show (511 : ℕ) = 2 ^ 9 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h2] at h1
  norm_num at h1
  rw [h1] at h
  omega

/- The same operations written with the built-in functions the kernel evaluates directly. -/

def stpR (ones X : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.sub X (Nat.land X ones)) (nat_lit 2))
    (Nat.land (Nat.add X ones) (Nat.mul (Nat.land X ones) (nat_lit 18446744073709551615)))

lemma stpR_eq (ones X : ℕ) : stpR ones X = stp ones X := rfl

def stp8R (ones X : ℕ) : ℕ :=
  stpR ones (stpR ones (stpR ones (stpR ones (stpR ones (stpR ones (stpR ones (stpR ones X)))))))

lemma stp8R_eq (ones X : ℕ) : stp8R ones X = (stp ones)^[8] X := rfl

def selR (high NH X : ℕ) : ℕ :=
  Nat.land X (Nat.mul (Nat.div (Nat.sub high (Nat.land (Nat.sub NH X) high))
    (nat_lit 9223372036854775808)) (nat_lit 18446744073709551615))

lemma selR_eq (high NH X : ℕ) : selR high NH X = sel high NH X := rfl

lemma beqR_true {X : ℕ} (h : Nat.beq X (nat_lit 0) = true) : X = 0 := Nat.eq_of_beq_eq_true h

lemma beqR_false {X : ℕ} (h : X ≠ 0) : Nat.beq X (nat_lit 0) = false := by
  cases hh : Nat.beq X (nat_lit 0)
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

/-- Repeat: stop when every lane is zero; refuse if some lane has a bit at position 55 or above;
otherwise zero the lanes below their start and take eight steps. -/
def runR (ones high guard NH : ℕ) : ℕ → ℕ → Bool
  | 0, X => Nat.beq X (nat_lit 0)
  | f + 1, X =>
      cond (Nat.beq X (nat_lit 0)) true
        (cond (Nat.beq (Nat.land X guard) (nat_lit 0))
          (runR ones high guard NH f (stp8R ones (selR high NH X))) false)

theorem runR_sound (L : ℕ) (n : ℕ → ℕ)
    (hn : ∀ i < L, 0 < n i ∧ n i ≤ 9223372036854775808) :
    ∀ (f t : ℕ) (y : ℕ → ℕ),
      (∀ i < L, y i < B) →
      (∀ i < L, (y i ≠ 0 → y i = T^[t] (n i)) ∧ (y i = 0 → ∃ s, T^[s] (n i) < n i)) →
      runR (pack (fun _ => 1) L) (pack (fun _ => 9223372036854775808) L)
        (pack (fun _ => 18410715276690587648) L)
        (pack (fun i => n i - 1 + 9223372036854775808) L) f (pack y L) = true →
      ∀ i < L, ∃ s, T^[s] (n i) < n i := by
  intro f
  induction f with
  | zero =>
    intro t y hyB hinv h i hi
    rw [runR] at h
    exact (hinv i hi).2 (pack_eq_zero (beqR_true h) i hi)
  | succ f ih =>
    intro t y hyB hinv h i hi
    by_cases h0 : pack y L = 0
    · exact (hinv i hi).2 (pack_eq_zero h0 i hi)
    · rw [runR, beqR_false h0, cond_false] at h
      cases hg : Nat.beq (Nat.land (pack y L) (pack (fun _ => 18410715276690587648) L)) (nat_lit 0)
      · rw [hg, cond_false] at h
        exact absurd h (by decide)
      · rw [hg, cond_true] at h
        have hg' : pack y L &&& pack (fun _ => 18410715276690587648) L = 0 := beqR_true hg
        have hy55 : ∀ j < L, y j < 36028797018963968 := by
          intro j hj
          rw [pack_and hyB (fun _ _ => by norm_num [B])] at hg'
          exact lt_of_and_guard (y j) (by have := hyB j hj; simpa [B] using this)
            (pack_eq_zero hg' j hj)
        have hy63 : ∀ j < L, y j < 9223372036854775808 := fun j hj =>
          lt_trans (hy55 j hj) (by norm_num)
        have hp8 : (2 : ℕ) ^ 8 = 256 := by norm_num
        rw [selR_eq, stp8R_eq, sel_pack y n L hy63 hn,
          stp_iter_pack 8 _ L (fun j hj => by
            have := hy55 j hj
            rw [hp8]
            split_ifs <;> omega)] at h
        refine ih (8 + t) _ ?_ ?_ h i hi
        · intro j hj
          have h1 := hy55 j hj
          have h2 := Titer_le 8 (if y j < n j then 0 else y j)
          have h3 : (if y j < n j then 0 else y j) ≤ y j := by split_ifs <;> omega
          rw [hp8] at h2
          simp only [B]
          omega
        · intro j hj
          obtain ⟨hne, hz⟩ := hinv j hj
          have hnj := (hn j hj).1
          by_cases hlt : y j < n j
          · simp only [if_pos hlt, Titer_zero]
            refine ⟨fun hc => absurd rfl hc, fun _ => ?_⟩
            by_cases hy0 : y j = 0
            · exact hz hy0
            · exact ⟨t, by rw [← hne hy0]; exact hlt⟩
          · simp only [if_neg hlt]
            have hyne : y j ≠ 0 := by omega
            refine ⟨fun _ => ?_, fun hc => ?_⟩
            · rw [Function.iterate_add_apply, ← hne hyne]
            · exact absurd hc (Nat.pos_iff_ne_zero.mp (Titer_pos 8 (by omega)))

/-- `2 ^ k` lanes each holding `1` -/
def onesC : ℕ → ℕ
  | 0 => 1
  | k + 1 => onesC k * (1 + B ^ (2 ^ k))

/-- `2 ^ k` lanes holding `0, 1, 2, …` -/
def idxC : ℕ → ℕ
  | 0 => 0
  | k + 1 => idxC k + B ^ (2 ^ k) * (idxC k + 2 ^ k * onesC k)

lemma pack_split (f : ℕ → ℕ) (L M : ℕ) :
    pack f (L + M) = pack f L + B ^ L * pack (fun i => f (L + i)) M := by
  simp only [pack, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_add]; ring)

lemma onesC_eq (k : ℕ) : onesC k = pack (fun _ => 1) (2 ^ k) := by
  induction k with
  | zero => simp [onesC, pack]
  | succ k ih =>
    rw [onesC, pow_succ, mul_two, pack_split, ← ih]
    ring

lemma idxC_eq (k : ℕ) : idxC k = pack (fun i => i) (2 ^ k) := by
  induction k with
  | zero => simp [idxC, pack]
  | succ k ih =>
    have h1 : pack (fun i => 2 ^ k + i) (2 ^ k) = idxC k + 2 ^ k * onesC k := by
      rw [ih, onesC_eq, mul_comm, pack_mul, pack_add]
      exact pack_congr (fun i _ => by ring)
    rw [idxC, pow_succ, mul_two, pack_split, h1, ← ih]

/-- the `2 ^ k` numbers `b, b + 4, b + 8, …` all drop below themselves -/
def batch (k b : ℕ) : Bool :=
  runR (onesC k) (onesC k * 9223372036854775808) (onesC k * 18410715276690587648)
    (b * onesC k + 4 * idxC k - onesC k + onesC k * 9223372036854775808) 120
    (b * onesC k + 4 * idxC k)

theorem batch_sound (k b : ℕ) (hb : 0 < b) (hb' : b + 4 * 2 ^ k ≤ 9223372036854775808)
    (h : batch k b = true) : ∀ i < 2 ^ k, ∃ s, T^[s] (b + 4 * i) < b + 4 * i := by
  have e1 : onesC k * 9223372036854775808 = pack (fun _ => 9223372036854775808) (2 ^ k) := by
    rw [onesC_eq, pack_mul]
  have eG : onesC k * 18410715276690587648 = pack (fun _ => 18410715276690587648) (2 ^ k) := by
    rw [onesC_eq, pack_mul]
  have e2 : b * onesC k + 4 * idxC k = pack (fun i => b + 4 * i) (2 ^ k) := by
    rw [onesC_eq, idxC_eq, mul_comm b, mul_comm 4, pack_mul, pack_mul, pack_add]
    exact pack_congr (fun i _ => by ring)
  have e3 : b * onesC k + 4 * idxC k - onesC k + onesC k * 9223372036854775808
      = pack (fun i => b + 4 * i - 1 + 9223372036854775808) (2 ^ k) := by
    rw [e1, e2, onesC_eq, pack_sub (fun i _ => by omega), pack_add]
  unfold batch at h
  rw [e3, e1, eG, e2, onesC_eq] at h
  refine runR_sound (2 ^ k) (fun i => b + 4 * i) (fun i hi => ⟨by omega, by omega⟩) 120 0 _ ?_ ?_ h
  · intro i hi
    simp only [B]
    omega
  · intro i hi
    exact ⟨fun _ => rfl, fun hc => by omega⟩

/-- the `t`-th batch of `2 ^ 12` numbers -/
def blk (t : ℕ) : Bool := batch 12 (3 + 16384 * t)

lemma blk_ext (m : ℕ) (h : ∀ t, t < m → blk t = true) (hm : blk m = true) :
    ∀ t, t < m + 1 → blk t = true := by
  intro t ht
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
  · exact h t hlt
  · exact hm

lemma T2_lt (n : ℕ) (h : n % 4 = 1) (h1 : 1 < n) : T (T n) < n := by
  unfold T
  split_ifs <;> omega

theorem a0 : ∀ t, t < 0 → blk t = true := fun t h => absurd h (Nat.not_lt_zero t)

theorem a1 : ∀ t, t < 1 → blk t = true := blk_ext 0 a0 (by decide +kernel)
theorem a2 : ∀ t, t < 2 → blk t = true := blk_ext 1 a1 (by decide +kernel)
theorem a3 : ∀ t, t < 3 → blk t = true := blk_ext 2 a2 (by decide +kernel)
theorem a4 : ∀ t, t < 4 → blk t = true := blk_ext 3 a3 (by decide +kernel)
theorem a5 : ∀ t, t < 5 → blk t = true := blk_ext 4 a4 (by decide +kernel)
theorem a6 : ∀ t, t < 6 → blk t = true := blk_ext 5 a5 (by decide +kernel)
theorem a7 : ∀ t, t < 7 → blk t = true := blk_ext 6 a6 (by decide +kernel)
theorem a8 : ∀ t, t < 8 → blk t = true := blk_ext 7 a7 (by decide +kernel)
theorem a9 : ∀ t, t < 9 → blk t = true := blk_ext 8 a8 (by decide +kernel)
theorem a10 : ∀ t, t < 10 → blk t = true := blk_ext 9 a9 (by decide +kernel)
theorem a11 : ∀ t, t < 11 → blk t = true := blk_ext 10 a10 (by decide +kernel)
theorem a12 : ∀ t, t < 12 → blk t = true := blk_ext 11 a11 (by decide +kernel)
theorem a13 : ∀ t, t < 13 → blk t = true := blk_ext 12 a12 (by decide +kernel)
theorem a14 : ∀ t, t < 14 → blk t = true := blk_ext 13 a13 (by decide +kernel)
theorem a15 : ∀ t, t < 15 → blk t = true := blk_ext 14 a14 (by decide +kernel)
theorem a16 : ∀ t, t < 16 → blk t = true := blk_ext 15 a15 (by decide +kernel)
theorem a17 : ∀ t, t < 17 → blk t = true := blk_ext 16 a16 (by decide +kernel)
theorem a18 : ∀ t, t < 18 → blk t = true := blk_ext 17 a17 (by decide +kernel)
theorem a19 : ∀ t, t < 19 → blk t = true := blk_ext 18 a18 (by decide +kernel)
theorem a20 : ∀ t, t < 20 → blk t = true := blk_ext 19 a19 (by decide +kernel)
theorem a21 : ∀ t, t < 21 → blk t = true := blk_ext 20 a20 (by decide +kernel)
theorem a22 : ∀ t, t < 22 → blk t = true := blk_ext 21 a21 (by decide +kernel)
theorem a23 : ∀ t, t < 23 → blk t = true := blk_ext 22 a22 (by decide +kernel)
theorem a24 : ∀ t, t < 24 → blk t = true := blk_ext 23 a23 (by decide +kernel)
theorem a25 : ∀ t, t < 25 → blk t = true := blk_ext 24 a24 (by decide +kernel)
theorem a26 : ∀ t, t < 26 → blk t = true := blk_ext 25 a25 (by decide +kernel)
theorem a27 : ∀ t, t < 27 → blk t = true := blk_ext 26 a26 (by decide +kernel)
theorem a28 : ∀ t, t < 28 → blk t = true := blk_ext 27 a27 (by decide +kernel)
theorem a29 : ∀ t, t < 29 → blk t = true := blk_ext 28 a28 (by decide +kernel)
theorem a30 : ∀ t, t < 30 → blk t = true := blk_ext 29 a29 (by decide +kernel)
theorem a31 : ∀ t, t < 31 → blk t = true := blk_ext 30 a30 (by decide +kernel)
theorem a32 : ∀ t, t < 32 → blk t = true := blk_ext 31 a31 (by decide +kernel)
theorem a33 : ∀ t, t < 33 → blk t = true := blk_ext 32 a32 (by decide +kernel)
theorem a34 : ∀ t, t < 34 → blk t = true := blk_ext 33 a33 (by decide +kernel)
theorem a35 : ∀ t, t < 35 → blk t = true := blk_ext 34 a34 (by decide +kernel)
theorem a36 : ∀ t, t < 36 → blk t = true := blk_ext 35 a35 (by decide +kernel)
theorem a37 : ∀ t, t < 37 → blk t = true := blk_ext 36 a36 (by decide +kernel)
theorem a38 : ∀ t, t < 38 → blk t = true := blk_ext 37 a37 (by decide +kernel)
theorem a39 : ∀ t, t < 39 → blk t = true := blk_ext 38 a38 (by decide +kernel)
theorem a40 : ∀ t, t < 40 → blk t = true := blk_ext 39 a39 (by decide +kernel)
theorem a41 : ∀ t, t < 41 → blk t = true := blk_ext 40 a40 (by decide +kernel)
theorem a42 : ∀ t, t < 42 → blk t = true := blk_ext 41 a41 (by decide +kernel)
theorem a43 : ∀ t, t < 43 → blk t = true := blk_ext 42 a42 (by decide +kernel)
theorem a44 : ∀ t, t < 44 → blk t = true := blk_ext 43 a43 (by decide +kernel)
theorem a45 : ∀ t, t < 45 → blk t = true := blk_ext 44 a44 (by decide +kernel)
theorem a46 : ∀ t, t < 46 → blk t = true := blk_ext 45 a45 (by decide +kernel)
theorem a47 : ∀ t, t < 47 → blk t = true := blk_ext 46 a46 (by decide +kernel)
theorem a48 : ∀ t, t < 48 → blk t = true := blk_ext 47 a47 (by decide +kernel)
theorem a49 : ∀ t, t < 49 → blk t = true := blk_ext 48 a48 (by decide +kernel)
theorem a50 : ∀ t, t < 50 → blk t = true := blk_ext 49 a49 (by decide +kernel)
theorem a51 : ∀ t, t < 51 → blk t = true := blk_ext 50 a50 (by decide +kernel)
theorem a52 : ∀ t, t < 52 → blk t = true := blk_ext 51 a51 (by decide +kernel)
theorem a53 : ∀ t, t < 53 → blk t = true := blk_ext 52 a52 (by decide +kernel)
theorem a54 : ∀ t, t < 54 → blk t = true := blk_ext 53 a53 (by decide +kernel)
theorem a55 : ∀ t, t < 55 → blk t = true := blk_ext 54 a54 (by decide +kernel)
theorem a56 : ∀ t, t < 56 → blk t = true := blk_ext 55 a55 (by decide +kernel)
theorem a57 : ∀ t, t < 57 → blk t = true := blk_ext 56 a56 (by decide +kernel)
theorem a58 : ∀ t, t < 58 → blk t = true := blk_ext 57 a57 (by decide +kernel)
theorem a59 : ∀ t, t < 59 → blk t = true := blk_ext 58 a58 (by decide +kernel)
theorem a60 : ∀ t, t < 60 → blk t = true := blk_ext 59 a59 (by decide +kernel)
theorem a61 : ∀ t, t < 61 → blk t = true := blk_ext 60 a60 (by decide +kernel)
theorem a62 : ∀ t, t < 62 → blk t = true := blk_ext 61 a61 (by decide +kernel)
theorem a63 : ∀ t, t < 63 → blk t = true := blk_ext 62 a62 (by decide +kernel)
theorem a64 : ∀ t, t < 64 → blk t = true := blk_ext 63 a63 (by decide +kernel)
theorem a65 : ∀ t, t < 65 → blk t = true := blk_ext 64 a64 (by decide +kernel)
theorem a66 : ∀ t, t < 66 → blk t = true := blk_ext 65 a65 (by decide +kernel)
theorem a67 : ∀ t, t < 67 → blk t = true := blk_ext 66 a66 (by decide +kernel)
theorem a68 : ∀ t, t < 68 → blk t = true := blk_ext 67 a67 (by decide +kernel)
theorem a69 : ∀ t, t < 69 → blk t = true := blk_ext 68 a68 (by decide +kernel)
theorem a70 : ∀ t, t < 70 → blk t = true := blk_ext 69 a69 (by decide +kernel)
theorem a71 : ∀ t, t < 71 → blk t = true := blk_ext 70 a70 (by decide +kernel)
theorem a72 : ∀ t, t < 72 → blk t = true := blk_ext 71 a71 (by decide +kernel)
theorem a73 : ∀ t, t < 73 → blk t = true := blk_ext 72 a72 (by decide +kernel)
theorem a74 : ∀ t, t < 74 → blk t = true := blk_ext 73 a73 (by decide +kernel)
theorem a75 : ∀ t, t < 75 → blk t = true := blk_ext 74 a74 (by decide +kernel)
theorem a76 : ∀ t, t < 76 → blk t = true := blk_ext 75 a75 (by decide +kernel)
theorem a77 : ∀ t, t < 77 → blk t = true := blk_ext 76 a76 (by decide +kernel)
theorem a78 : ∀ t, t < 78 → blk t = true := blk_ext 77 a77 (by decide +kernel)
theorem a79 : ∀ t, t < 79 → blk t = true := blk_ext 78 a78 (by decide +kernel)
theorem a80 : ∀ t, t < 80 → blk t = true := blk_ext 79 a79 (by decide +kernel)
theorem a81 : ∀ t, t < 81 → blk t = true := blk_ext 80 a80 (by decide +kernel)
theorem a82 : ∀ t, t < 82 → blk t = true := blk_ext 81 a81 (by decide +kernel)
theorem a83 : ∀ t, t < 83 → blk t = true := blk_ext 82 a82 (by decide +kernel)
theorem a84 : ∀ t, t < 84 → blk t = true := blk_ext 83 a83 (by decide +kernel)
theorem a85 : ∀ t, t < 85 → blk t = true := blk_ext 84 a84 (by decide +kernel)
theorem a86 : ∀ t, t < 86 → blk t = true := blk_ext 85 a85 (by decide +kernel)
theorem a87 : ∀ t, t < 87 → blk t = true := blk_ext 86 a86 (by decide +kernel)
theorem a88 : ∀ t, t < 88 → blk t = true := blk_ext 87 a87 (by decide +kernel)
theorem a89 : ∀ t, t < 89 → blk t = true := blk_ext 88 a88 (by decide +kernel)
theorem a90 : ∀ t, t < 90 → blk t = true := blk_ext 89 a89 (by decide +kernel)
theorem a91 : ∀ t, t < 91 → blk t = true := blk_ext 90 a90 (by decide +kernel)
theorem a92 : ∀ t, t < 92 → blk t = true := blk_ext 91 a91 (by decide +kernel)
theorem a93 : ∀ t, t < 93 → blk t = true := blk_ext 92 a92 (by decide +kernel)
theorem a94 : ∀ t, t < 94 → blk t = true := blk_ext 93 a93 (by decide +kernel)
theorem a95 : ∀ t, t < 95 → blk t = true := blk_ext 94 a94 (by decide +kernel)
theorem a96 : ∀ t, t < 96 → blk t = true := blk_ext 95 a95 (by decide +kernel)
theorem a97 : ∀ t, t < 97 → blk t = true := blk_ext 96 a96 (by decide +kernel)
theorem a98 : ∀ t, t < 98 → blk t = true := blk_ext 97 a97 (by decide +kernel)
theorem a99 : ∀ t, t < 99 → blk t = true := blk_ext 98 a98 (by decide +kernel)
theorem a100 : ∀ t, t < 100 → blk t = true := blk_ext 99 a99 (by decide +kernel)
theorem a101 : ∀ t, t < 101 → blk t = true := blk_ext 100 a100 (by decide +kernel)
theorem a102 : ∀ t, t < 102 → blk t = true := blk_ext 101 a101 (by decide +kernel)
theorem a103 : ∀ t, t < 103 → blk t = true := blk_ext 102 a102 (by decide +kernel)
theorem a104 : ∀ t, t < 104 → blk t = true := blk_ext 103 a103 (by decide +kernel)
theorem a105 : ∀ t, t < 105 → blk t = true := blk_ext 104 a104 (by decide +kernel)
theorem a106 : ∀ t, t < 106 → blk t = true := blk_ext 105 a105 (by decide +kernel)
theorem a107 : ∀ t, t < 107 → blk t = true := blk_ext 106 a106 (by decide +kernel)
theorem a108 : ∀ t, t < 108 → blk t = true := blk_ext 107 a107 (by decide +kernel)
theorem a109 : ∀ t, t < 109 → blk t = true := blk_ext 108 a108 (by decide +kernel)
theorem a110 : ∀ t, t < 110 → blk t = true := blk_ext 109 a109 (by decide +kernel)
theorem a111 : ∀ t, t < 111 → blk t = true := blk_ext 110 a110 (by decide +kernel)
theorem a112 : ∀ t, t < 112 → blk t = true := blk_ext 111 a111 (by decide +kernel)
theorem a113 : ∀ t, t < 113 → blk t = true := blk_ext 112 a112 (by decide +kernel)
theorem a114 : ∀ t, t < 114 → blk t = true := blk_ext 113 a113 (by decide +kernel)
theorem a115 : ∀ t, t < 115 → blk t = true := blk_ext 114 a114 (by decide +kernel)
theorem a116 : ∀ t, t < 116 → blk t = true := blk_ext 115 a115 (by decide +kernel)
theorem a117 : ∀ t, t < 117 → blk t = true := blk_ext 116 a116 (by decide +kernel)
theorem a118 : ∀ t, t < 118 → blk t = true := blk_ext 117 a117 (by decide +kernel)
theorem a119 : ∀ t, t < 119 → blk t = true := blk_ext 118 a118 (by decide +kernel)
theorem a120 : ∀ t, t < 120 → blk t = true := blk_ext 119 a119 (by decide +kernel)
theorem a121 : ∀ t, t < 121 → blk t = true := blk_ext 120 a120 (by decide +kernel)
theorem a122 : ∀ t, t < 122 → blk t = true := blk_ext 121 a121 (by decide +kernel)
theorem a123 : ∀ t, t < 123 → blk t = true := blk_ext 122 a122 (by decide +kernel)
theorem a124 : ∀ t, t < 124 → blk t = true := blk_ext 123 a123 (by decide +kernel)
theorem a125 : ∀ t, t < 125 → blk t = true := blk_ext 124 a124 (by decide +kernel)
theorem a126 : ∀ t, t < 126 → blk t = true := blk_ext 125 a125 (by decide +kernel)
theorem a127 : ∀ t, t < 127 → blk t = true := blk_ext 126 a126 (by decide +kernel)
theorem a128 : ∀ t, t < 128 → blk t = true := blk_ext 127 a127 (by decide +kernel)
theorem a129 : ∀ t, t < 129 → blk t = true := blk_ext 128 a128 (by decide +kernel)
theorem a130 : ∀ t, t < 130 → blk t = true := blk_ext 129 a129 (by decide +kernel)
theorem a131 : ∀ t, t < 131 → blk t = true := blk_ext 130 a130 (by decide +kernel)
theorem a132 : ∀ t, t < 132 → blk t = true := blk_ext 131 a131 (by decide +kernel)
theorem a133 : ∀ t, t < 133 → blk t = true := blk_ext 132 a132 (by decide +kernel)
theorem a134 : ∀ t, t < 134 → blk t = true := blk_ext 133 a133 (by decide +kernel)
theorem a135 : ∀ t, t < 135 → blk t = true := blk_ext 134 a134 (by decide +kernel)
theorem a136 : ∀ t, t < 136 → blk t = true := blk_ext 135 a135 (by decide +kernel)
theorem a137 : ∀ t, t < 137 → blk t = true := blk_ext 136 a136 (by decide +kernel)
theorem a138 : ∀ t, t < 138 → blk t = true := blk_ext 137 a137 (by decide +kernel)
theorem a139 : ∀ t, t < 139 → blk t = true := blk_ext 138 a138 (by decide +kernel)
theorem a140 : ∀ t, t < 140 → blk t = true := blk_ext 139 a139 (by decide +kernel)
theorem a141 : ∀ t, t < 141 → blk t = true := blk_ext 140 a140 (by decide +kernel)
theorem a142 : ∀ t, t < 142 → blk t = true := blk_ext 141 a141 (by decide +kernel)
theorem a143 : ∀ t, t < 143 → blk t = true := blk_ext 142 a142 (by decide +kernel)
theorem a144 : ∀ t, t < 144 → blk t = true := blk_ext 143 a143 (by decide +kernel)
theorem a145 : ∀ t, t < 145 → blk t = true := blk_ext 144 a144 (by decide +kernel)
theorem a146 : ∀ t, t < 146 → blk t = true := blk_ext 145 a145 (by decide +kernel)
theorem a147 : ∀ t, t < 147 → blk t = true := blk_ext 146 a146 (by decide +kernel)
theorem a148 : ∀ t, t < 148 → blk t = true := blk_ext 147 a147 (by decide +kernel)
theorem a149 : ∀ t, t < 149 → blk t = true := blk_ext 148 a148 (by decide +kernel)
theorem a150 : ∀ t, t < 150 → blk t = true := blk_ext 149 a149 (by decide +kernel)
theorem a151 : ∀ t, t < 151 → blk t = true := blk_ext 150 a150 (by decide +kernel)
theorem a152 : ∀ t, t < 152 → blk t = true := blk_ext 151 a151 (by decide +kernel)
theorem a153 : ∀ t, t < 153 → blk t = true := blk_ext 152 a152 (by decide +kernel)
theorem a154 : ∀ t, t < 154 → blk t = true := blk_ext 153 a153 (by decide +kernel)
theorem a155 : ∀ t, t < 155 → blk t = true := blk_ext 154 a154 (by decide +kernel)
theorem a156 : ∀ t, t < 156 → blk t = true := blk_ext 155 a155 (by decide +kernel)
theorem a157 : ∀ t, t < 157 → blk t = true := blk_ext 156 a156 (by decide +kernel)
theorem a158 : ∀ t, t < 158 → blk t = true := blk_ext 157 a157 (by decide +kernel)
theorem a159 : ∀ t, t < 159 → blk t = true := blk_ext 158 a158 (by decide +kernel)
theorem a160 : ∀ t, t < 160 → blk t = true := blk_ext 159 a159 (by decide +kernel)
theorem a161 : ∀ t, t < 161 → blk t = true := blk_ext 160 a160 (by decide +kernel)
theorem a162 : ∀ t, t < 162 → blk t = true := blk_ext 161 a161 (by decide +kernel)
theorem a163 : ∀ t, t < 163 → blk t = true := blk_ext 162 a162 (by decide +kernel)
theorem a164 : ∀ t, t < 164 → blk t = true := blk_ext 163 a163 (by decide +kernel)
theorem a165 : ∀ t, t < 165 → blk t = true := blk_ext 164 a164 (by decide +kernel)
theorem a166 : ∀ t, t < 166 → blk t = true := blk_ext 165 a165 (by decide +kernel)
theorem a167 : ∀ t, t < 167 → blk t = true := blk_ext 166 a166 (by decide +kernel)
theorem a168 : ∀ t, t < 168 → blk t = true := blk_ext 167 a167 (by decide +kernel)
theorem a169 : ∀ t, t < 169 → blk t = true := blk_ext 168 a168 (by decide +kernel)
theorem a170 : ∀ t, t < 170 → blk t = true := blk_ext 169 a169 (by decide +kernel)
theorem a171 : ∀ t, t < 171 → blk t = true := blk_ext 170 a170 (by decide +kernel)
theorem a172 : ∀ t, t < 172 → blk t = true := blk_ext 171 a171 (by decide +kernel)
theorem a173 : ∀ t, t < 173 → blk t = true := blk_ext 172 a172 (by decide +kernel)
theorem a174 : ∀ t, t < 174 → blk t = true := blk_ext 173 a173 (by decide +kernel)
theorem a175 : ∀ t, t < 175 → blk t = true := blk_ext 174 a174 (by decide +kernel)
theorem a176 : ∀ t, t < 176 → blk t = true := blk_ext 175 a175 (by decide +kernel)
theorem a177 : ∀ t, t < 177 → blk t = true := blk_ext 176 a176 (by decide +kernel)
theorem a178 : ∀ t, t < 178 → blk t = true := blk_ext 177 a177 (by decide +kernel)
theorem a179 : ∀ t, t < 179 → blk t = true := blk_ext 178 a178 (by decide +kernel)
theorem a180 : ∀ t, t < 180 → blk t = true := blk_ext 179 a179 (by decide +kernel)
theorem a181 : ∀ t, t < 181 → blk t = true := blk_ext 180 a180 (by decide +kernel)
theorem a182 : ∀ t, t < 182 → blk t = true := blk_ext 181 a181 (by decide +kernel)
theorem a183 : ∀ t, t < 183 → blk t = true := blk_ext 182 a182 (by decide +kernel)
theorem a184 : ∀ t, t < 184 → blk t = true := blk_ext 183 a183 (by decide +kernel)
theorem a185 : ∀ t, t < 185 → blk t = true := blk_ext 184 a184 (by decide +kernel)
theorem a186 : ∀ t, t < 186 → blk t = true := blk_ext 185 a185 (by decide +kernel)
theorem a187 : ∀ t, t < 187 → blk t = true := blk_ext 186 a186 (by decide +kernel)
theorem a188 : ∀ t, t < 188 → blk t = true := blk_ext 187 a187 (by decide +kernel)
theorem a189 : ∀ t, t < 189 → blk t = true := blk_ext 188 a188 (by decide +kernel)
theorem a190 : ∀ t, t < 190 → blk t = true := blk_ext 189 a189 (by decide +kernel)
theorem a191 : ∀ t, t < 191 → blk t = true := blk_ext 190 a190 (by decide +kernel)
theorem a192 : ∀ t, t < 192 → blk t = true := blk_ext 191 a191 (by decide +kernel)
theorem a193 : ∀ t, t < 193 → blk t = true := blk_ext 192 a192 (by decide +kernel)
theorem a194 : ∀ t, t < 194 → blk t = true := blk_ext 193 a193 (by decide +kernel)
theorem a195 : ∀ t, t < 195 → blk t = true := blk_ext 194 a194 (by decide +kernel)
theorem a196 : ∀ t, t < 196 → blk t = true := blk_ext 195 a195 (by decide +kernel)
theorem a197 : ∀ t, t < 197 → blk t = true := blk_ext 196 a196 (by decide +kernel)
theorem a198 : ∀ t, t < 198 → blk t = true := blk_ext 197 a197 (by decide +kernel)
theorem a199 : ∀ t, t < 199 → blk t = true := blk_ext 198 a198 (by decide +kernel)
theorem a200 : ∀ t, t < 200 → blk t = true := blk_ext 199 a199 (by decide +kernel)
theorem a201 : ∀ t, t < 201 → blk t = true := blk_ext 200 a200 (by decide +kernel)
theorem a202 : ∀ t, t < 202 → blk t = true := blk_ext 201 a201 (by decide +kernel)
theorem a203 : ∀ t, t < 203 → blk t = true := blk_ext 202 a202 (by decide +kernel)
theorem a204 : ∀ t, t < 204 → blk t = true := blk_ext 203 a203 (by decide +kernel)
theorem a205 : ∀ t, t < 205 → blk t = true := blk_ext 204 a204 (by decide +kernel)
theorem a206 : ∀ t, t < 206 → blk t = true := blk_ext 205 a205 (by decide +kernel)
theorem a207 : ∀ t, t < 207 → blk t = true := blk_ext 206 a206 (by decide +kernel)
theorem a208 : ∀ t, t < 208 → blk t = true := blk_ext 207 a207 (by decide +kernel)
theorem a209 : ∀ t, t < 209 → blk t = true := blk_ext 208 a208 (by decide +kernel)
theorem a210 : ∀ t, t < 210 → blk t = true := blk_ext 209 a209 (by decide +kernel)
theorem a211 : ∀ t, t < 211 → blk t = true := blk_ext 210 a210 (by decide +kernel)
theorem a212 : ∀ t, t < 212 → blk t = true := blk_ext 211 a211 (by decide +kernel)
theorem a213 : ∀ t, t < 213 → blk t = true := blk_ext 212 a212 (by decide +kernel)
theorem a214 : ∀ t, t < 214 → blk t = true := blk_ext 213 a213 (by decide +kernel)
theorem a215 : ∀ t, t < 215 → blk t = true := blk_ext 214 a214 (by decide +kernel)
theorem a216 : ∀ t, t < 216 → blk t = true := blk_ext 215 a215 (by decide +kernel)
theorem a217 : ∀ t, t < 217 → blk t = true := blk_ext 216 a216 (by decide +kernel)
theorem a218 : ∀ t, t < 218 → blk t = true := blk_ext 217 a217 (by decide +kernel)
theorem a219 : ∀ t, t < 219 → blk t = true := blk_ext 218 a218 (by decide +kernel)
theorem a220 : ∀ t, t < 220 → blk t = true := blk_ext 219 a219 (by decide +kernel)
theorem a221 : ∀ t, t < 221 → blk t = true := blk_ext 220 a220 (by decide +kernel)
theorem a222 : ∀ t, t < 222 → blk t = true := blk_ext 221 a221 (by decide +kernel)
theorem a223 : ∀ t, t < 223 → blk t = true := blk_ext 222 a222 (by decide +kernel)
theorem a224 : ∀ t, t < 224 → blk t = true := blk_ext 223 a223 (by decide +kernel)
theorem a225 : ∀ t, t < 225 → blk t = true := blk_ext 224 a224 (by decide +kernel)
theorem a226 : ∀ t, t < 226 → blk t = true := blk_ext 225 a225 (by decide +kernel)
theorem a227 : ∀ t, t < 227 → blk t = true := blk_ext 226 a226 (by decide +kernel)
theorem a228 : ∀ t, t < 228 → blk t = true := blk_ext 227 a227 (by decide +kernel)
theorem a229 : ∀ t, t < 229 → blk t = true := blk_ext 228 a228 (by decide +kernel)
theorem a230 : ∀ t, t < 230 → blk t = true := blk_ext 229 a229 (by decide +kernel)
theorem a231 : ∀ t, t < 231 → blk t = true := blk_ext 230 a230 (by decide +kernel)
theorem a232 : ∀ t, t < 232 → blk t = true := blk_ext 231 a231 (by decide +kernel)
theorem a233 : ∀ t, t < 233 → blk t = true := blk_ext 232 a232 (by decide +kernel)
theorem a234 : ∀ t, t < 234 → blk t = true := blk_ext 233 a233 (by decide +kernel)
theorem a235 : ∀ t, t < 235 → blk t = true := blk_ext 234 a234 (by decide +kernel)
theorem a236 : ∀ t, t < 236 → blk t = true := blk_ext 235 a235 (by decide +kernel)
theorem a237 : ∀ t, t < 237 → blk t = true := blk_ext 236 a236 (by decide +kernel)
theorem a238 : ∀ t, t < 238 → blk t = true := blk_ext 237 a237 (by decide +kernel)
theorem a239 : ∀ t, t < 239 → blk t = true := blk_ext 238 a238 (by decide +kernel)
theorem a240 : ∀ t, t < 240 → blk t = true := blk_ext 239 a239 (by decide +kernel)
theorem a241 : ∀ t, t < 241 → blk t = true := blk_ext 240 a240 (by decide +kernel)
theorem a242 : ∀ t, t < 242 → blk t = true := blk_ext 241 a241 (by decide +kernel)
theorem a243 : ∀ t, t < 243 → blk t = true := blk_ext 242 a242 (by decide +kernel)
theorem a244 : ∀ t, t < 244 → blk t = true := blk_ext 243 a243 (by decide +kernel)
theorem a245 : ∀ t, t < 245 → blk t = true := blk_ext 244 a244 (by decide +kernel)
theorem a246 : ∀ t, t < 246 → blk t = true := blk_ext 245 a245 (by decide +kernel)
theorem a247 : ∀ t, t < 247 → blk t = true := blk_ext 246 a246 (by decide +kernel)
theorem a248 : ∀ t, t < 248 → blk t = true := blk_ext 247 a247 (by decide +kernel)
theorem a249 : ∀ t, t < 249 → blk t = true := blk_ext 248 a248 (by decide +kernel)
theorem a250 : ∀ t, t < 250 → blk t = true := blk_ext 249 a249 (by decide +kernel)
theorem a251 : ∀ t, t < 251 → blk t = true := blk_ext 250 a250 (by decide +kernel)
theorem a252 : ∀ t, t < 252 → blk t = true := blk_ext 251 a251 (by decide +kernel)
theorem a253 : ∀ t, t < 253 → blk t = true := blk_ext 252 a252 (by decide +kernel)
theorem a254 : ∀ t, t < 254 → blk t = true := blk_ext 253 a253 (by decide +kernel)
theorem a255 : ∀ t, t < 255 → blk t = true := blk_ext 254 a254 (by decide +kernel)
theorem a256 : ∀ t, t < 256 → blk t = true := blk_ext 255 a255 (by decide +kernel)
theorem a257 : ∀ t, t < 257 → blk t = true := blk_ext 256 a256 (by decide +kernel)
theorem a258 : ∀ t, t < 258 → blk t = true := blk_ext 257 a257 (by decide +kernel)
theorem a259 : ∀ t, t < 259 → blk t = true := blk_ext 258 a258 (by decide +kernel)
theorem a260 : ∀ t, t < 260 → blk t = true := blk_ext 259 a259 (by decide +kernel)
theorem a261 : ∀ t, t < 261 → blk t = true := blk_ext 260 a260 (by decide +kernel)
theorem a262 : ∀ t, t < 262 → blk t = true := blk_ext 261 a261 (by decide +kernel)
theorem a263 : ∀ t, t < 263 → blk t = true := blk_ext 262 a262 (by decide +kernel)
theorem a264 : ∀ t, t < 264 → blk t = true := blk_ext 263 a263 (by decide +kernel)
theorem a265 : ∀ t, t < 265 → blk t = true := blk_ext 264 a264 (by decide +kernel)
theorem a266 : ∀ t, t < 266 → blk t = true := blk_ext 265 a265 (by decide +kernel)
theorem a267 : ∀ t, t < 267 → blk t = true := blk_ext 266 a266 (by decide +kernel)
theorem a268 : ∀ t, t < 268 → blk t = true := blk_ext 267 a267 (by decide +kernel)
theorem a269 : ∀ t, t < 269 → blk t = true := blk_ext 268 a268 (by decide +kernel)
theorem a270 : ∀ t, t < 270 → blk t = true := blk_ext 269 a269 (by decide +kernel)
theorem a271 : ∀ t, t < 271 → blk t = true := blk_ext 270 a270 (by decide +kernel)
theorem a272 : ∀ t, t < 272 → blk t = true := blk_ext 271 a271 (by decide +kernel)
theorem a273 : ∀ t, t < 273 → blk t = true := blk_ext 272 a272 (by decide +kernel)
theorem a274 : ∀ t, t < 274 → blk t = true := blk_ext 273 a273 (by decide +kernel)
theorem a275 : ∀ t, t < 275 → blk t = true := blk_ext 274 a274 (by decide +kernel)
theorem a276 : ∀ t, t < 276 → blk t = true := blk_ext 275 a275 (by decide +kernel)
theorem a277 : ∀ t, t < 277 → blk t = true := blk_ext 276 a276 (by decide +kernel)
theorem a278 : ∀ t, t < 278 → blk t = true := blk_ext 277 a277 (by decide +kernel)
theorem a279 : ∀ t, t < 279 → blk t = true := blk_ext 278 a278 (by decide +kernel)
theorem a280 : ∀ t, t < 280 → blk t = true := blk_ext 279 a279 (by decide +kernel)
theorem a281 : ∀ t, t < 281 → blk t = true := blk_ext 280 a280 (by decide +kernel)
theorem a282 : ∀ t, t < 282 → blk t = true := blk_ext 281 a281 (by decide +kernel)
theorem a283 : ∀ t, t < 283 → blk t = true := blk_ext 282 a282 (by decide +kernel)
theorem a284 : ∀ t, t < 284 → blk t = true := blk_ext 283 a283 (by decide +kernel)
theorem a285 : ∀ t, t < 285 → blk t = true := blk_ext 284 a284 (by decide +kernel)
theorem a286 : ∀ t, t < 286 → blk t = true := blk_ext 285 a285 (by decide +kernel)
theorem a287 : ∀ t, t < 287 → blk t = true := blk_ext 286 a286 (by decide +kernel)
theorem a288 : ∀ t, t < 288 → blk t = true := blk_ext 287 a287 (by decide +kernel)
theorem a289 : ∀ t, t < 289 → blk t = true := blk_ext 288 a288 (by decide +kernel)
theorem a290 : ∀ t, t < 290 → blk t = true := blk_ext 289 a289 (by decide +kernel)
theorem a291 : ∀ t, t < 291 → blk t = true := blk_ext 290 a290 (by decide +kernel)
theorem a292 : ∀ t, t < 292 → blk t = true := blk_ext 291 a291 (by decide +kernel)
theorem a293 : ∀ t, t < 293 → blk t = true := blk_ext 292 a292 (by decide +kernel)
theorem a294 : ∀ t, t < 294 → blk t = true := blk_ext 293 a293 (by decide +kernel)
theorem a295 : ∀ t, t < 295 → blk t = true := blk_ext 294 a294 (by decide +kernel)
theorem a296 : ∀ t, t < 296 → blk t = true := blk_ext 295 a295 (by decide +kernel)
theorem a297 : ∀ t, t < 297 → blk t = true := blk_ext 296 a296 (by decide +kernel)
theorem a298 : ∀ t, t < 298 → blk t = true := blk_ext 297 a297 (by decide +kernel)
theorem a299 : ∀ t, t < 299 → blk t = true := blk_ext 298 a298 (by decide +kernel)
theorem a300 : ∀ t, t < 300 → blk t = true := blk_ext 299 a299 (by decide +kernel)
theorem a301 : ∀ t, t < 301 → blk t = true := blk_ext 300 a300 (by decide +kernel)
theorem a302 : ∀ t, t < 302 → blk t = true := blk_ext 301 a301 (by decide +kernel)
theorem a303 : ∀ t, t < 303 → blk t = true := blk_ext 302 a302 (by decide +kernel)
theorem a304 : ∀ t, t < 304 → blk t = true := blk_ext 303 a303 (by decide +kernel)
theorem a305 : ∀ t, t < 305 → blk t = true := blk_ext 304 a304 (by decide +kernel)
theorem a306 : ∀ t, t < 306 → blk t = true := blk_ext 305 a305 (by decide +kernel)
theorem a307 : ∀ t, t < 307 → blk t = true := blk_ext 306 a306 (by decide +kernel)
theorem a308 : ∀ t, t < 308 → blk t = true := blk_ext 307 a307 (by decide +kernel)
theorem a309 : ∀ t, t < 309 → blk t = true := blk_ext 308 a308 (by decide +kernel)
theorem a310 : ∀ t, t < 310 → blk t = true := blk_ext 309 a309 (by decide +kernel)
theorem a311 : ∀ t, t < 311 → blk t = true := blk_ext 310 a310 (by decide +kernel)
theorem a312 : ∀ t, t < 312 → blk t = true := blk_ext 311 a311 (by decide +kernel)
theorem a313 : ∀ t, t < 313 → blk t = true := blk_ext 312 a312 (by decide +kernel)
theorem a314 : ∀ t, t < 314 → blk t = true := blk_ext 313 a313 (by decide +kernel)
theorem a315 : ∀ t, t < 315 → blk t = true := blk_ext 314 a314 (by decide +kernel)
theorem a316 : ∀ t, t < 316 → blk t = true := blk_ext 315 a315 (by decide +kernel)
theorem a317 : ∀ t, t < 317 → blk t = true := blk_ext 316 a316 (by decide +kernel)
theorem a318 : ∀ t, t < 318 → blk t = true := blk_ext 317 a317 (by decide +kernel)
theorem a319 : ∀ t, t < 319 → blk t = true := blk_ext 318 a318 (by decide +kernel)
theorem a320 : ∀ t, t < 320 → blk t = true := blk_ext 319 a319 (by decide +kernel)
theorem a321 : ∀ t, t < 321 → blk t = true := blk_ext 320 a320 (by decide +kernel)
theorem a322 : ∀ t, t < 322 → blk t = true := blk_ext 321 a321 (by decide +kernel)
theorem a323 : ∀ t, t < 323 → blk t = true := blk_ext 322 a322 (by decide +kernel)
theorem a324 : ∀ t, t < 324 → blk t = true := blk_ext 323 a323 (by decide +kernel)
theorem a325 : ∀ t, t < 325 → blk t = true := blk_ext 324 a324 (by decide +kernel)
theorem a326 : ∀ t, t < 326 → blk t = true := blk_ext 325 a325 (by decide +kernel)
theorem a327 : ∀ t, t < 327 → blk t = true := blk_ext 326 a326 (by decide +kernel)
theorem a328 : ∀ t, t < 328 → blk t = true := blk_ext 327 a327 (by decide +kernel)
theorem a329 : ∀ t, t < 329 → blk t = true := blk_ext 328 a328 (by decide +kernel)
theorem a330 : ∀ t, t < 330 → blk t = true := blk_ext 329 a329 (by decide +kernel)
theorem a331 : ∀ t, t < 331 → blk t = true := blk_ext 330 a330 (by decide +kernel)
theorem a332 : ∀ t, t < 332 → blk t = true := blk_ext 331 a331 (by decide +kernel)
theorem a333 : ∀ t, t < 333 → blk t = true := blk_ext 332 a332 (by decide +kernel)
theorem a334 : ∀ t, t < 334 → blk t = true := blk_ext 333 a333 (by decide +kernel)
theorem a335 : ∀ t, t < 335 → blk t = true := blk_ext 334 a334 (by decide +kernel)
theorem a336 : ∀ t, t < 336 → blk t = true := blk_ext 335 a335 (by decide +kernel)
theorem a337 : ∀ t, t < 337 → blk t = true := blk_ext 336 a336 (by decide +kernel)
theorem a338 : ∀ t, t < 338 → blk t = true := blk_ext 337 a337 (by decide +kernel)
theorem a339 : ∀ t, t < 339 → blk t = true := blk_ext 338 a338 (by decide +kernel)
theorem a340 : ∀ t, t < 340 → blk t = true := blk_ext 339 a339 (by decide +kernel)
theorem a341 : ∀ t, t < 341 → blk t = true := blk_ext 340 a340 (by decide +kernel)
theorem a342 : ∀ t, t < 342 → blk t = true := blk_ext 341 a341 (by decide +kernel)
theorem a343 : ∀ t, t < 343 → blk t = true := blk_ext 342 a342 (by decide +kernel)
theorem a344 : ∀ t, t < 344 → blk t = true := blk_ext 343 a343 (by decide +kernel)
theorem a345 : ∀ t, t < 345 → blk t = true := blk_ext 344 a344 (by decide +kernel)
theorem a346 : ∀ t, t < 346 → blk t = true := blk_ext 345 a345 (by decide +kernel)
theorem a347 : ∀ t, t < 347 → blk t = true := blk_ext 346 a346 (by decide +kernel)
theorem a348 : ∀ t, t < 348 → blk t = true := blk_ext 347 a347 (by decide +kernel)
theorem a349 : ∀ t, t < 349 → blk t = true := blk_ext 348 a348 (by decide +kernel)
theorem a350 : ∀ t, t < 350 → blk t = true := blk_ext 349 a349 (by decide +kernel)
theorem a351 : ∀ t, t < 351 → blk t = true := blk_ext 350 a350 (by decide +kernel)
theorem a352 : ∀ t, t < 352 → blk t = true := blk_ext 351 a351 (by decide +kernel)
theorem a353 : ∀ t, t < 353 → blk t = true := blk_ext 352 a352 (by decide +kernel)
theorem a354 : ∀ t, t < 354 → blk t = true := blk_ext 353 a353 (by decide +kernel)
theorem a355 : ∀ t, t < 355 → blk t = true := blk_ext 354 a354 (by decide +kernel)
theorem a356 : ∀ t, t < 356 → blk t = true := blk_ext 355 a355 (by decide +kernel)
theorem a357 : ∀ t, t < 357 → blk t = true := blk_ext 356 a356 (by decide +kernel)
theorem a358 : ∀ t, t < 358 → blk t = true := blk_ext 357 a357 (by decide +kernel)
theorem a359 : ∀ t, t < 359 → blk t = true := blk_ext 358 a358 (by decide +kernel)
theorem a360 : ∀ t, t < 360 → blk t = true := blk_ext 359 a359 (by decide +kernel)
theorem a361 : ∀ t, t < 361 → blk t = true := blk_ext 360 a360 (by decide +kernel)
theorem a362 : ∀ t, t < 362 → blk t = true := blk_ext 361 a361 (by decide +kernel)
theorem a363 : ∀ t, t < 363 → blk t = true := blk_ext 362 a362 (by decide +kernel)
theorem a364 : ∀ t, t < 364 → blk t = true := blk_ext 363 a363 (by decide +kernel)
theorem a365 : ∀ t, t < 365 → blk t = true := blk_ext 364 a364 (by decide +kernel)
theorem a366 : ∀ t, t < 366 → blk t = true := blk_ext 365 a365 (by decide +kernel)
theorem a367 : ∀ t, t < 367 → blk t = true := blk_ext 366 a366 (by decide +kernel)
theorem a368 : ∀ t, t < 368 → blk t = true := blk_ext 367 a367 (by decide +kernel)
theorem a369 : ∀ t, t < 369 → blk t = true := blk_ext 368 a368 (by decide +kernel)
theorem a370 : ∀ t, t < 370 → blk t = true := blk_ext 369 a369 (by decide +kernel)
theorem a371 : ∀ t, t < 371 → blk t = true := blk_ext 370 a370 (by decide +kernel)
theorem a372 : ∀ t, t < 372 → blk t = true := blk_ext 371 a371 (by decide +kernel)
theorem a373 : ∀ t, t < 373 → blk t = true := blk_ext 372 a372 (by decide +kernel)
theorem a374 : ∀ t, t < 374 → blk t = true := blk_ext 373 a373 (by decide +kernel)
theorem a375 : ∀ t, t < 375 → blk t = true := blk_ext 374 a374 (by decide +kernel)
theorem a376 : ∀ t, t < 376 → blk t = true := blk_ext 375 a375 (by decide +kernel)
theorem a377 : ∀ t, t < 377 → blk t = true := blk_ext 376 a376 (by decide +kernel)
theorem a378 : ∀ t, t < 378 → blk t = true := blk_ext 377 a377 (by decide +kernel)
theorem a379 : ∀ t, t < 379 → blk t = true := blk_ext 378 a378 (by decide +kernel)
theorem a380 : ∀ t, t < 380 → blk t = true := blk_ext 379 a379 (by decide +kernel)
theorem a381 : ∀ t, t < 381 → blk t = true := blk_ext 380 a380 (by decide +kernel)
theorem a382 : ∀ t, t < 382 → blk t = true := blk_ext 381 a381 (by decide +kernel)
theorem a383 : ∀ t, t < 383 → blk t = true := blk_ext 382 a382 (by decide +kernel)
theorem a384 : ∀ t, t < 384 → blk t = true := blk_ext 383 a383 (by decide +kernel)
theorem a385 : ∀ t, t < 385 → blk t = true := blk_ext 384 a384 (by decide +kernel)
theorem a386 : ∀ t, t < 386 → blk t = true := blk_ext 385 a385 (by decide +kernel)
theorem a387 : ∀ t, t < 387 → blk t = true := blk_ext 386 a386 (by decide +kernel)
theorem a388 : ∀ t, t < 388 → blk t = true := blk_ext 387 a387 (by decide +kernel)
theorem a389 : ∀ t, t < 389 → blk t = true := blk_ext 388 a388 (by decide +kernel)
theorem a390 : ∀ t, t < 390 → blk t = true := blk_ext 389 a389 (by decide +kernel)
theorem a391 : ∀ t, t < 391 → blk t = true := blk_ext 390 a390 (by decide +kernel)
theorem a392 : ∀ t, t < 392 → blk t = true := blk_ext 391 a391 (by decide +kernel)
theorem a393 : ∀ t, t < 393 → blk t = true := blk_ext 392 a392 (by decide +kernel)
theorem a394 : ∀ t, t < 394 → blk t = true := blk_ext 393 a393 (by decide +kernel)
theorem a395 : ∀ t, t < 395 → blk t = true := blk_ext 394 a394 (by decide +kernel)
theorem a396 : ∀ t, t < 396 → blk t = true := blk_ext 395 a395 (by decide +kernel)
theorem a397 : ∀ t, t < 397 → blk t = true := blk_ext 396 a396 (by decide +kernel)
theorem a398 : ∀ t, t < 398 → blk t = true := blk_ext 397 a397 (by decide +kernel)
theorem a399 : ∀ t, t < 399 → blk t = true := blk_ext 398 a398 (by decide +kernel)
theorem a400 : ∀ t, t < 400 → blk t = true := blk_ext 399 a399 (by decide +kernel)
theorem a401 : ∀ t, t < 401 → blk t = true := blk_ext 400 a400 (by decide +kernel)
theorem a402 : ∀ t, t < 402 → blk t = true := blk_ext 401 a401 (by decide +kernel)
theorem a403 : ∀ t, t < 403 → blk t = true := blk_ext 402 a402 (by decide +kernel)
theorem a404 : ∀ t, t < 404 → blk t = true := blk_ext 403 a403 (by decide +kernel)
theorem a405 : ∀ t, t < 405 → blk t = true := blk_ext 404 a404 (by decide +kernel)
theorem a406 : ∀ t, t < 406 → blk t = true := blk_ext 405 a405 (by decide +kernel)
theorem a407 : ∀ t, t < 407 → blk t = true := blk_ext 406 a406 (by decide +kernel)
theorem a408 : ∀ t, t < 408 → blk t = true := blk_ext 407 a407 (by decide +kernel)
theorem a409 : ∀ t, t < 409 → blk t = true := blk_ext 408 a408 (by decide +kernel)
theorem a410 : ∀ t, t < 410 → blk t = true := blk_ext 409 a409 (by decide +kernel)
theorem a411 : ∀ t, t < 411 → blk t = true := blk_ext 410 a410 (by decide +kernel)
theorem a412 : ∀ t, t < 412 → blk t = true := blk_ext 411 a411 (by decide +kernel)
theorem a413 : ∀ t, t < 413 → blk t = true := blk_ext 412 a412 (by decide +kernel)
theorem a414 : ∀ t, t < 414 → blk t = true := blk_ext 413 a413 (by decide +kernel)
theorem a415 : ∀ t, t < 415 → blk t = true := blk_ext 414 a414 (by decide +kernel)
theorem a416 : ∀ t, t < 416 → blk t = true := blk_ext 415 a415 (by decide +kernel)
theorem a417 : ∀ t, t < 417 → blk t = true := blk_ext 416 a416 (by decide +kernel)
theorem a418 : ∀ t, t < 418 → blk t = true := blk_ext 417 a417 (by decide +kernel)
theorem a419 : ∀ t, t < 419 → blk t = true := blk_ext 418 a418 (by decide +kernel)
theorem a420 : ∀ t, t < 420 → blk t = true := blk_ext 419 a419 (by decide +kernel)
theorem a421 : ∀ t, t < 421 → blk t = true := blk_ext 420 a420 (by decide +kernel)
theorem a422 : ∀ t, t < 422 → blk t = true := blk_ext 421 a421 (by decide +kernel)
theorem a423 : ∀ t, t < 423 → blk t = true := blk_ext 422 a422 (by decide +kernel)
theorem a424 : ∀ t, t < 424 → blk t = true := blk_ext 423 a423 (by decide +kernel)
theorem a425 : ∀ t, t < 425 → blk t = true := blk_ext 424 a424 (by decide +kernel)
theorem a426 : ∀ t, t < 426 → blk t = true := blk_ext 425 a425 (by decide +kernel)
theorem a427 : ∀ t, t < 427 → blk t = true := blk_ext 426 a426 (by decide +kernel)
theorem a428 : ∀ t, t < 428 → blk t = true := blk_ext 427 a427 (by decide +kernel)
theorem a429 : ∀ t, t < 429 → blk t = true := blk_ext 428 a428 (by decide +kernel)
theorem a430 : ∀ t, t < 430 → blk t = true := blk_ext 429 a429 (by decide +kernel)
theorem a431 : ∀ t, t < 431 → blk t = true := blk_ext 430 a430 (by decide +kernel)
theorem a432 : ∀ t, t < 432 → blk t = true := blk_ext 431 a431 (by decide +kernel)
theorem a433 : ∀ t, t < 433 → blk t = true := blk_ext 432 a432 (by decide +kernel)
theorem a434 : ∀ t, t < 434 → blk t = true := blk_ext 433 a433 (by decide +kernel)
theorem a435 : ∀ t, t < 435 → blk t = true := blk_ext 434 a434 (by decide +kernel)
theorem a436 : ∀ t, t < 436 → blk t = true := blk_ext 435 a435 (by decide +kernel)
theorem a437 : ∀ t, t < 437 → blk t = true := blk_ext 436 a436 (by decide +kernel)
theorem a438 : ∀ t, t < 438 → blk t = true := blk_ext 437 a437 (by decide +kernel)
theorem a439 : ∀ t, t < 439 → blk t = true := blk_ext 438 a438 (by decide +kernel)
theorem a440 : ∀ t, t < 440 → blk t = true := blk_ext 439 a439 (by decide +kernel)
theorem a441 : ∀ t, t < 441 → blk t = true := blk_ext 440 a440 (by decide +kernel)
theorem a442 : ∀ t, t < 442 → blk t = true := blk_ext 441 a441 (by decide +kernel)
theorem a443 : ∀ t, t < 443 → blk t = true := blk_ext 442 a442 (by decide +kernel)
theorem a444 : ∀ t, t < 444 → blk t = true := blk_ext 443 a443 (by decide +kernel)
theorem a445 : ∀ t, t < 445 → blk t = true := blk_ext 444 a444 (by decide +kernel)
theorem a446 : ∀ t, t < 446 → blk t = true := blk_ext 445 a445 (by decide +kernel)
theorem a447 : ∀ t, t < 447 → blk t = true := blk_ext 446 a446 (by decide +kernel)
theorem a448 : ∀ t, t < 448 → blk t = true := blk_ext 447 a447 (by decide +kernel)
theorem a449 : ∀ t, t < 449 → blk t = true := blk_ext 448 a448 (by decide +kernel)
theorem a450 : ∀ t, t < 450 → blk t = true := blk_ext 449 a449 (by decide +kernel)
theorem a451 : ∀ t, t < 451 → blk t = true := blk_ext 450 a450 (by decide +kernel)
theorem a452 : ∀ t, t < 452 → blk t = true := blk_ext 451 a451 (by decide +kernel)
theorem a453 : ∀ t, t < 453 → blk t = true := blk_ext 452 a452 (by decide +kernel)
theorem a454 : ∀ t, t < 454 → blk t = true := blk_ext 453 a453 (by decide +kernel)
theorem a455 : ∀ t, t < 455 → blk t = true := blk_ext 454 a454 (by decide +kernel)
theorem a456 : ∀ t, t < 456 → blk t = true := blk_ext 455 a455 (by decide +kernel)
theorem a457 : ∀ t, t < 457 → blk t = true := blk_ext 456 a456 (by decide +kernel)
theorem a458 : ∀ t, t < 458 → blk t = true := blk_ext 457 a457 (by decide +kernel)
theorem a459 : ∀ t, t < 459 → blk t = true := blk_ext 458 a458 (by decide +kernel)
theorem a460 : ∀ t, t < 460 → blk t = true := blk_ext 459 a459 (by decide +kernel)
theorem a461 : ∀ t, t < 461 → blk t = true := blk_ext 460 a460 (by decide +kernel)
theorem a462 : ∀ t, t < 462 → blk t = true := blk_ext 461 a461 (by decide +kernel)
theorem a463 : ∀ t, t < 463 → blk t = true := blk_ext 462 a462 (by decide +kernel)
theorem a464 : ∀ t, t < 464 → blk t = true := blk_ext 463 a463 (by decide +kernel)
theorem a465 : ∀ t, t < 465 → blk t = true := blk_ext 464 a464 (by decide +kernel)
theorem a466 : ∀ t, t < 466 → blk t = true := blk_ext 465 a465 (by decide +kernel)
theorem a467 : ∀ t, t < 467 → blk t = true := blk_ext 466 a466 (by decide +kernel)
theorem a468 : ∀ t, t < 468 → blk t = true := blk_ext 467 a467 (by decide +kernel)
theorem a469 : ∀ t, t < 469 → blk t = true := blk_ext 468 a468 (by decide +kernel)
theorem a470 : ∀ t, t < 470 → blk t = true := blk_ext 469 a469 (by decide +kernel)
theorem a471 : ∀ t, t < 471 → blk t = true := blk_ext 470 a470 (by decide +kernel)
theorem a472 : ∀ t, t < 472 → blk t = true := blk_ext 471 a471 (by decide +kernel)
theorem a473 : ∀ t, t < 473 → blk t = true := blk_ext 472 a472 (by decide +kernel)
theorem a474 : ∀ t, t < 474 → blk t = true := blk_ext 473 a473 (by decide +kernel)
theorem a475 : ∀ t, t < 475 → blk t = true := blk_ext 474 a474 (by decide +kernel)
theorem a476 : ∀ t, t < 476 → blk t = true := blk_ext 475 a475 (by decide +kernel)
theorem a477 : ∀ t, t < 477 → blk t = true := blk_ext 476 a476 (by decide +kernel)
theorem a478 : ∀ t, t < 478 → blk t = true := blk_ext 477 a477 (by decide +kernel)
theorem a479 : ∀ t, t < 479 → blk t = true := blk_ext 478 a478 (by decide +kernel)
theorem a480 : ∀ t, t < 480 → blk t = true := blk_ext 479 a479 (by decide +kernel)
theorem a481 : ∀ t, t < 481 → blk t = true := blk_ext 480 a480 (by decide +kernel)
theorem a482 : ∀ t, t < 482 → blk t = true := blk_ext 481 a481 (by decide +kernel)
theorem a483 : ∀ t, t < 483 → blk t = true := blk_ext 482 a482 (by decide +kernel)
theorem a484 : ∀ t, t < 484 → blk t = true := blk_ext 483 a483 (by decide +kernel)
theorem a485 : ∀ t, t < 485 → blk t = true := blk_ext 484 a484 (by decide +kernel)
theorem a486 : ∀ t, t < 486 → blk t = true := blk_ext 485 a485 (by decide +kernel)
theorem a487 : ∀ t, t < 487 → blk t = true := blk_ext 486 a486 (by decide +kernel)
theorem a488 : ∀ t, t < 488 → blk t = true := blk_ext 487 a487 (by decide +kernel)
theorem a489 : ∀ t, t < 489 → blk t = true := blk_ext 488 a488 (by decide +kernel)
theorem a490 : ∀ t, t < 490 → blk t = true := blk_ext 489 a489 (by decide +kernel)
theorem a491 : ∀ t, t < 491 → blk t = true := blk_ext 490 a490 (by decide +kernel)
theorem a492 : ∀ t, t < 492 → blk t = true := blk_ext 491 a491 (by decide +kernel)
theorem a493 : ∀ t, t < 493 → blk t = true := blk_ext 492 a492 (by decide +kernel)
theorem a494 : ∀ t, t < 494 → blk t = true := blk_ext 493 a493 (by decide +kernel)
theorem a495 : ∀ t, t < 495 → blk t = true := blk_ext 494 a494 (by decide +kernel)
theorem a496 : ∀ t, t < 496 → blk t = true := blk_ext 495 a495 (by decide +kernel)
theorem a497 : ∀ t, t < 497 → blk t = true := blk_ext 496 a496 (by decide +kernel)
theorem a498 : ∀ t, t < 498 → blk t = true := blk_ext 497 a497 (by decide +kernel)
theorem a499 : ∀ t, t < 499 → blk t = true := blk_ext 498 a498 (by decide +kernel)
theorem a500 : ∀ t, t < 500 → blk t = true := blk_ext 499 a499 (by decide +kernel)
theorem a501 : ∀ t, t < 501 → blk t = true := blk_ext 500 a500 (by decide +kernel)
theorem a502 : ∀ t, t < 502 → blk t = true := blk_ext 501 a501 (by decide +kernel)
theorem a503 : ∀ t, t < 503 → blk t = true := blk_ext 502 a502 (by decide +kernel)
theorem a504 : ∀ t, t < 504 → blk t = true := blk_ext 503 a503 (by decide +kernel)
theorem a505 : ∀ t, t < 505 → blk t = true := blk_ext 504 a504 (by decide +kernel)
theorem a506 : ∀ t, t < 506 → blk t = true := blk_ext 505 a505 (by decide +kernel)
theorem a507 : ∀ t, t < 507 → blk t = true := blk_ext 506 a506 (by decide +kernel)
theorem a508 : ∀ t, t < 508 → blk t = true := blk_ext 507 a507 (by decide +kernel)
theorem a509 : ∀ t, t < 509 → blk t = true := blk_ext 508 a508 (by decide +kernel)
theorem a510 : ∀ t, t < 510 → blk t = true := blk_ext 509 a509 (by decide +kernel)
theorem a511 : ∀ t, t < 511 → blk t = true := blk_ext 510 a510 (by decide +kernel)
theorem a512 : ∀ t, t < 512 → blk t = true := blk_ext 511 a511 (by decide +kernel)
theorem a513 : ∀ t, t < 513 → blk t = true := blk_ext 512 a512 (by decide +kernel)
theorem a514 : ∀ t, t < 514 → blk t = true := blk_ext 513 a513 (by decide +kernel)
theorem a515 : ∀ t, t < 515 → blk t = true := blk_ext 514 a514 (by decide +kernel)
theorem a516 : ∀ t, t < 516 → blk t = true := blk_ext 515 a515 (by decide +kernel)
theorem a517 : ∀ t, t < 517 → blk t = true := blk_ext 516 a516 (by decide +kernel)
theorem a518 : ∀ t, t < 518 → blk t = true := blk_ext 517 a517 (by decide +kernel)
theorem a519 : ∀ t, t < 519 → blk t = true := blk_ext 518 a518 (by decide +kernel)
theorem a520 : ∀ t, t < 520 → blk t = true := blk_ext 519 a519 (by decide +kernel)
theorem a521 : ∀ t, t < 521 → blk t = true := blk_ext 520 a520 (by decide +kernel)
theorem a522 : ∀ t, t < 522 → blk t = true := blk_ext 521 a521 (by decide +kernel)
theorem a523 : ∀ t, t < 523 → blk t = true := blk_ext 522 a522 (by decide +kernel)
theorem a524 : ∀ t, t < 524 → blk t = true := blk_ext 523 a523 (by decide +kernel)
theorem a525 : ∀ t, t < 525 → blk t = true := blk_ext 524 a524 (by decide +kernel)
theorem a526 : ∀ t, t < 526 → blk t = true := blk_ext 525 a525 (by decide +kernel)
theorem a527 : ∀ t, t < 527 → blk t = true := blk_ext 526 a526 (by decide +kernel)
theorem a528 : ∀ t, t < 528 → blk t = true := blk_ext 527 a527 (by decide +kernel)
theorem a529 : ∀ t, t < 529 → blk t = true := blk_ext 528 a528 (by decide +kernel)
theorem a530 : ∀ t, t < 530 → blk t = true := blk_ext 529 a529 (by decide +kernel)
theorem a531 : ∀ t, t < 531 → blk t = true := blk_ext 530 a530 (by decide +kernel)
theorem a532 : ∀ t, t < 532 → blk t = true := blk_ext 531 a531 (by decide +kernel)
theorem a533 : ∀ t, t < 533 → blk t = true := blk_ext 532 a532 (by decide +kernel)
theorem a534 : ∀ t, t < 534 → blk t = true := blk_ext 533 a533 (by decide +kernel)
theorem a535 : ∀ t, t < 535 → blk t = true := blk_ext 534 a534 (by decide +kernel)
theorem a536 : ∀ t, t < 536 → blk t = true := blk_ext 535 a535 (by decide +kernel)
theorem a537 : ∀ t, t < 537 → blk t = true := blk_ext 536 a536 (by decide +kernel)
theorem a538 : ∀ t, t < 538 → blk t = true := blk_ext 537 a537 (by decide +kernel)
theorem a539 : ∀ t, t < 539 → blk t = true := blk_ext 538 a538 (by decide +kernel)
theorem a540 : ∀ t, t < 540 → blk t = true := blk_ext 539 a539 (by decide +kernel)
theorem a541 : ∀ t, t < 541 → blk t = true := blk_ext 540 a540 (by decide +kernel)
theorem a542 : ∀ t, t < 542 → blk t = true := blk_ext 541 a541 (by decide +kernel)
theorem a543 : ∀ t, t < 543 → blk t = true := blk_ext 542 a542 (by decide +kernel)
theorem a544 : ∀ t, t < 544 → blk t = true := blk_ext 543 a543 (by decide +kernel)
theorem a545 : ∀ t, t < 545 → blk t = true := blk_ext 544 a544 (by decide +kernel)
theorem a546 : ∀ t, t < 546 → blk t = true := blk_ext 545 a545 (by decide +kernel)
theorem a547 : ∀ t, t < 547 → blk t = true := blk_ext 546 a546 (by decide +kernel)
theorem a548 : ∀ t, t < 548 → blk t = true := blk_ext 547 a547 (by decide +kernel)
theorem a549 : ∀ t, t < 549 → blk t = true := blk_ext 548 a548 (by decide +kernel)
theorem a550 : ∀ t, t < 550 → blk t = true := blk_ext 549 a549 (by decide +kernel)
theorem a551 : ∀ t, t < 551 → blk t = true := blk_ext 550 a550 (by decide +kernel)
theorem a552 : ∀ t, t < 552 → blk t = true := blk_ext 551 a551 (by decide +kernel)
theorem a553 : ∀ t, t < 553 → blk t = true := blk_ext 552 a552 (by decide +kernel)
theorem a554 : ∀ t, t < 554 → blk t = true := blk_ext 553 a553 (by decide +kernel)
theorem a555 : ∀ t, t < 555 → blk t = true := blk_ext 554 a554 (by decide +kernel)
theorem a556 : ∀ t, t < 556 → blk t = true := blk_ext 555 a555 (by decide +kernel)
theorem a557 : ∀ t, t < 557 → blk t = true := blk_ext 556 a556 (by decide +kernel)
theorem a558 : ∀ t, t < 558 → blk t = true := blk_ext 557 a557 (by decide +kernel)
theorem a559 : ∀ t, t < 559 → blk t = true := blk_ext 558 a558 (by decide +kernel)
theorem a560 : ∀ t, t < 560 → blk t = true := blk_ext 559 a559 (by decide +kernel)
theorem a561 : ∀ t, t < 561 → blk t = true := blk_ext 560 a560 (by decide +kernel)
theorem a562 : ∀ t, t < 562 → blk t = true := blk_ext 561 a561 (by decide +kernel)
theorem a563 : ∀ t, t < 563 → blk t = true := blk_ext 562 a562 (by decide +kernel)
theorem a564 : ∀ t, t < 564 → blk t = true := blk_ext 563 a563 (by decide +kernel)
theorem a565 : ∀ t, t < 565 → blk t = true := blk_ext 564 a564 (by decide +kernel)
theorem a566 : ∀ t, t < 566 → blk t = true := blk_ext 565 a565 (by decide +kernel)
theorem a567 : ∀ t, t < 567 → blk t = true := blk_ext 566 a566 (by decide +kernel)
theorem a568 : ∀ t, t < 568 → blk t = true := blk_ext 567 a567 (by decide +kernel)
theorem a569 : ∀ t, t < 569 → blk t = true := blk_ext 568 a568 (by decide +kernel)
theorem a570 : ∀ t, t < 570 → blk t = true := blk_ext 569 a569 (by decide +kernel)
theorem a571 : ∀ t, t < 571 → blk t = true := blk_ext 570 a570 (by decide +kernel)
theorem a572 : ∀ t, t < 572 → blk t = true := blk_ext 571 a571 (by decide +kernel)
theorem a573 : ∀ t, t < 573 → blk t = true := blk_ext 572 a572 (by decide +kernel)
theorem a574 : ∀ t, t < 574 → blk t = true := blk_ext 573 a573 (by decide +kernel)
theorem a575 : ∀ t, t < 575 → blk t = true := blk_ext 574 a574 (by decide +kernel)
theorem a576 : ∀ t, t < 576 → blk t = true := blk_ext 575 a575 (by decide +kernel)
theorem a577 : ∀ t, t < 577 → blk t = true := blk_ext 576 a576 (by decide +kernel)
theorem a578 : ∀ t, t < 578 → blk t = true := blk_ext 577 a577 (by decide +kernel)
theorem a579 : ∀ t, t < 579 → blk t = true := blk_ext 578 a578 (by decide +kernel)
theorem a580 : ∀ t, t < 580 → blk t = true := blk_ext 579 a579 (by decide +kernel)
theorem a581 : ∀ t, t < 581 → blk t = true := blk_ext 580 a580 (by decide +kernel)
theorem a582 : ∀ t, t < 582 → blk t = true := blk_ext 581 a581 (by decide +kernel)
theorem a583 : ∀ t, t < 583 → blk t = true := blk_ext 582 a582 (by decide +kernel)
theorem a584 : ∀ t, t < 584 → blk t = true := blk_ext 583 a583 (by decide +kernel)
theorem a585 : ∀ t, t < 585 → blk t = true := blk_ext 584 a584 (by decide +kernel)
theorem a586 : ∀ t, t < 586 → blk t = true := blk_ext 585 a585 (by decide +kernel)
theorem a587 : ∀ t, t < 587 → blk t = true := blk_ext 586 a586 (by decide +kernel)
theorem a588 : ∀ t, t < 588 → blk t = true := blk_ext 587 a587 (by decide +kernel)
theorem a589 : ∀ t, t < 589 → blk t = true := blk_ext 588 a588 (by decide +kernel)
theorem a590 : ∀ t, t < 590 → blk t = true := blk_ext 589 a589 (by decide +kernel)
theorem a591 : ∀ t, t < 591 → blk t = true := blk_ext 590 a590 (by decide +kernel)
theorem a592 : ∀ t, t < 592 → blk t = true := blk_ext 591 a591 (by decide +kernel)
theorem a593 : ∀ t, t < 593 → blk t = true := blk_ext 592 a592 (by decide +kernel)
theorem a594 : ∀ t, t < 594 → blk t = true := blk_ext 593 a593 (by decide +kernel)
theorem a595 : ∀ t, t < 595 → blk t = true := blk_ext 594 a594 (by decide +kernel)
theorem a596 : ∀ t, t < 596 → blk t = true := blk_ext 595 a595 (by decide +kernel)
theorem a597 : ∀ t, t < 597 → blk t = true := blk_ext 596 a596 (by decide +kernel)
theorem a598 : ∀ t, t < 598 → blk t = true := blk_ext 597 a597 (by decide +kernel)
theorem a599 : ∀ t, t < 599 → blk t = true := blk_ext 598 a598 (by decide +kernel)
theorem a600 : ∀ t, t < 600 → blk t = true := blk_ext 599 a599 (by decide +kernel)
theorem a601 : ∀ t, t < 601 → blk t = true := blk_ext 600 a600 (by decide +kernel)
theorem a602 : ∀ t, t < 602 → blk t = true := blk_ext 601 a601 (by decide +kernel)
theorem a603 : ∀ t, t < 603 → blk t = true := blk_ext 602 a602 (by decide +kernel)
theorem a604 : ∀ t, t < 604 → blk t = true := blk_ext 603 a603 (by decide +kernel)
theorem a605 : ∀ t, t < 605 → blk t = true := blk_ext 604 a604 (by decide +kernel)
theorem a606 : ∀ t, t < 606 → blk t = true := blk_ext 605 a605 (by decide +kernel)
theorem a607 : ∀ t, t < 607 → blk t = true := blk_ext 606 a606 (by decide +kernel)
theorem a608 : ∀ t, t < 608 → blk t = true := blk_ext 607 a607 (by decide +kernel)
theorem a609 : ∀ t, t < 609 → blk t = true := blk_ext 608 a608 (by decide +kernel)
theorem a610 : ∀ t, t < 610 → blk t = true := blk_ext 609 a609 (by decide +kernel)
theorem a611 : ∀ t, t < 611 → blk t = true := blk_ext 610 a610 (by decide +kernel)
theorem a612 : ∀ t, t < 612 → blk t = true := blk_ext 611 a611 (by decide +kernel)
theorem a613 : ∀ t, t < 613 → blk t = true := blk_ext 612 a612 (by decide +kernel)
theorem a614 : ∀ t, t < 614 → blk t = true := blk_ext 613 a613 (by decide +kernel)
theorem a615 : ∀ t, t < 615 → blk t = true := blk_ext 614 a614 (by decide +kernel)
theorem a616 : ∀ t, t < 616 → blk t = true := blk_ext 615 a615 (by decide +kernel)
theorem a617 : ∀ t, t < 617 → blk t = true := blk_ext 616 a616 (by decide +kernel)
theorem a618 : ∀ t, t < 618 → blk t = true := blk_ext 617 a617 (by decide +kernel)
theorem a619 : ∀ t, t < 619 → blk t = true := blk_ext 618 a618 (by decide +kernel)
theorem a620 : ∀ t, t < 620 → blk t = true := blk_ext 619 a619 (by decide +kernel)
theorem a621 : ∀ t, t < 621 → blk t = true := blk_ext 620 a620 (by decide +kernel)
theorem a622 : ∀ t, t < 622 → blk t = true := blk_ext 621 a621 (by decide +kernel)
theorem a623 : ∀ t, t < 623 → blk t = true := blk_ext 622 a622 (by decide +kernel)
theorem a624 : ∀ t, t < 624 → blk t = true := blk_ext 623 a623 (by decide +kernel)
theorem a625 : ∀ t, t < 625 → blk t = true := blk_ext 624 a624 (by decide +kernel)
theorem a626 : ∀ t, t < 626 → blk t = true := blk_ext 625 a625 (by decide +kernel)
theorem a627 : ∀ t, t < 627 → blk t = true := blk_ext 626 a626 (by decide +kernel)
theorem a628 : ∀ t, t < 628 → blk t = true := blk_ext 627 a627 (by decide +kernel)
theorem a629 : ∀ t, t < 629 → blk t = true := blk_ext 628 a628 (by decide +kernel)
theorem a630 : ∀ t, t < 630 → blk t = true := blk_ext 629 a629 (by decide +kernel)
theorem a631 : ∀ t, t < 631 → blk t = true := blk_ext 630 a630 (by decide +kernel)
theorem a632 : ∀ t, t < 632 → blk t = true := blk_ext 631 a631 (by decide +kernel)
theorem a633 : ∀ t, t < 633 → blk t = true := blk_ext 632 a632 (by decide +kernel)
theorem a634 : ∀ t, t < 634 → blk t = true := blk_ext 633 a633 (by decide +kernel)
theorem a635 : ∀ t, t < 635 → blk t = true := blk_ext 634 a634 (by decide +kernel)
theorem a636 : ∀ t, t < 636 → blk t = true := blk_ext 635 a635 (by decide +kernel)
theorem a637 : ∀ t, t < 637 → blk t = true := blk_ext 636 a636 (by decide +kernel)
theorem a638 : ∀ t, t < 638 → blk t = true := blk_ext 637 a637 (by decide +kernel)
theorem a639 : ∀ t, t < 639 → blk t = true := blk_ext 638 a638 (by decide +kernel)
theorem a640 : ∀ t, t < 640 → blk t = true := blk_ext 639 a639 (by decide +kernel)
theorem a641 : ∀ t, t < 641 → blk t = true := blk_ext 640 a640 (by decide +kernel)
theorem a642 : ∀ t, t < 642 → blk t = true := blk_ext 641 a641 (by decide +kernel)
theorem a643 : ∀ t, t < 643 → blk t = true := blk_ext 642 a642 (by decide +kernel)
theorem a644 : ∀ t, t < 644 → blk t = true := blk_ext 643 a643 (by decide +kernel)
theorem a645 : ∀ t, t < 645 → blk t = true := blk_ext 644 a644 (by decide +kernel)
theorem a646 : ∀ t, t < 646 → blk t = true := blk_ext 645 a645 (by decide +kernel)
theorem a647 : ∀ t, t < 647 → blk t = true := blk_ext 646 a646 (by decide +kernel)
theorem a648 : ∀ t, t < 648 → blk t = true := blk_ext 647 a647 (by decide +kernel)
theorem a649 : ∀ t, t < 649 → blk t = true := blk_ext 648 a648 (by decide +kernel)
theorem a650 : ∀ t, t < 650 → blk t = true := blk_ext 649 a649 (by decide +kernel)
theorem a651 : ∀ t, t < 651 → blk t = true := blk_ext 650 a650 (by decide +kernel)
theorem a652 : ∀ t, t < 652 → blk t = true := blk_ext 651 a651 (by decide +kernel)
theorem a653 : ∀ t, t < 653 → blk t = true := blk_ext 652 a652 (by decide +kernel)
theorem a654 : ∀ t, t < 654 → blk t = true := blk_ext 653 a653 (by decide +kernel)
theorem a655 : ∀ t, t < 655 → blk t = true := blk_ext 654 a654 (by decide +kernel)
theorem a656 : ∀ t, t < 656 → blk t = true := blk_ext 655 a655 (by decide +kernel)
theorem a657 : ∀ t, t < 657 → blk t = true := blk_ext 656 a656 (by decide +kernel)
theorem a658 : ∀ t, t < 658 → blk t = true := blk_ext 657 a657 (by decide +kernel)
theorem a659 : ∀ t, t < 659 → blk t = true := blk_ext 658 a658 (by decide +kernel)
theorem a660 : ∀ t, t < 660 → blk t = true := blk_ext 659 a659 (by decide +kernel)
theorem a661 : ∀ t, t < 661 → blk t = true := blk_ext 660 a660 (by decide +kernel)
theorem a662 : ∀ t, t < 662 → blk t = true := blk_ext 661 a661 (by decide +kernel)
theorem a663 : ∀ t, t < 663 → blk t = true := blk_ext 662 a662 (by decide +kernel)
theorem a664 : ∀ t, t < 664 → blk t = true := blk_ext 663 a663 (by decide +kernel)
theorem a665 : ∀ t, t < 665 → blk t = true := blk_ext 664 a664 (by decide +kernel)
theorem a666 : ∀ t, t < 666 → blk t = true := blk_ext 665 a665 (by decide +kernel)
theorem a667 : ∀ t, t < 667 → blk t = true := blk_ext 666 a666 (by decide +kernel)
theorem a668 : ∀ t, t < 668 → blk t = true := blk_ext 667 a667 (by decide +kernel)
theorem a669 : ∀ t, t < 669 → blk t = true := blk_ext 668 a668 (by decide +kernel)
theorem a670 : ∀ t, t < 670 → blk t = true := blk_ext 669 a669 (by decide +kernel)
theorem a671 : ∀ t, t < 671 → blk t = true := blk_ext 670 a670 (by decide +kernel)
theorem a672 : ∀ t, t < 672 → blk t = true := blk_ext 671 a671 (by decide +kernel)
theorem a673 : ∀ t, t < 673 → blk t = true := blk_ext 672 a672 (by decide +kernel)
theorem a674 : ∀ t, t < 674 → blk t = true := blk_ext 673 a673 (by decide +kernel)
theorem a675 : ∀ t, t < 675 → blk t = true := blk_ext 674 a674 (by decide +kernel)
theorem a676 : ∀ t, t < 676 → blk t = true := blk_ext 675 a675 (by decide +kernel)
theorem a677 : ∀ t, t < 677 → blk t = true := blk_ext 676 a676 (by decide +kernel)
theorem a678 : ∀ t, t < 678 → blk t = true := blk_ext 677 a677 (by decide +kernel)
theorem a679 : ∀ t, t < 679 → blk t = true := blk_ext 678 a678 (by decide +kernel)
theorem a680 : ∀ t, t < 680 → blk t = true := blk_ext 679 a679 (by decide +kernel)
theorem a681 : ∀ t, t < 681 → blk t = true := blk_ext 680 a680 (by decide +kernel)
theorem a682 : ∀ t, t < 682 → blk t = true := blk_ext 681 a681 (by decide +kernel)
theorem a683 : ∀ t, t < 683 → blk t = true := blk_ext 682 a682 (by decide +kernel)
theorem a684 : ∀ t, t < 684 → blk t = true := blk_ext 683 a683 (by decide +kernel)
theorem a685 : ∀ t, t < 685 → blk t = true := blk_ext 684 a684 (by decide +kernel)
theorem a686 : ∀ t, t < 686 → blk t = true := blk_ext 685 a685 (by decide +kernel)
theorem a687 : ∀ t, t < 687 → blk t = true := blk_ext 686 a686 (by decide +kernel)
theorem a688 : ∀ t, t < 688 → blk t = true := blk_ext 687 a687 (by decide +kernel)
theorem a689 : ∀ t, t < 689 → blk t = true := blk_ext 688 a688 (by decide +kernel)
theorem a690 : ∀ t, t < 690 → blk t = true := blk_ext 689 a689 (by decide +kernel)
theorem a691 : ∀ t, t < 691 → blk t = true := blk_ext 690 a690 (by decide +kernel)
theorem a692 : ∀ t, t < 692 → blk t = true := blk_ext 691 a691 (by decide +kernel)
theorem a693 : ∀ t, t < 693 → blk t = true := blk_ext 692 a692 (by decide +kernel)
theorem a694 : ∀ t, t < 694 → blk t = true := blk_ext 693 a693 (by decide +kernel)
theorem a695 : ∀ t, t < 695 → blk t = true := blk_ext 694 a694 (by decide +kernel)
theorem a696 : ∀ t, t < 696 → blk t = true := blk_ext 695 a695 (by decide +kernel)
theorem a697 : ∀ t, t < 697 → blk t = true := blk_ext 696 a696 (by decide +kernel)
theorem a698 : ∀ t, t < 698 → blk t = true := blk_ext 697 a697 (by decide +kernel)
theorem a699 : ∀ t, t < 699 → blk t = true := blk_ext 698 a698 (by decide +kernel)
theorem a700 : ∀ t, t < 700 → blk t = true := blk_ext 699 a699 (by decide +kernel)
theorem a701 : ∀ t, t < 701 → blk t = true := blk_ext 700 a700 (by decide +kernel)
theorem a702 : ∀ t, t < 702 → blk t = true := blk_ext 701 a701 (by decide +kernel)
theorem a703 : ∀ t, t < 703 → blk t = true := blk_ext 702 a702 (by decide +kernel)
theorem a704 : ∀ t, t < 704 → blk t = true := blk_ext 703 a703 (by decide +kernel)
theorem a705 : ∀ t, t < 705 → blk t = true := blk_ext 704 a704 (by decide +kernel)
theorem a706 : ∀ t, t < 706 → blk t = true := blk_ext 705 a705 (by decide +kernel)
theorem a707 : ∀ t, t < 707 → blk t = true := blk_ext 706 a706 (by decide +kernel)
theorem a708 : ∀ t, t < 708 → blk t = true := blk_ext 707 a707 (by decide +kernel)
theorem a709 : ∀ t, t < 709 → blk t = true := blk_ext 708 a708 (by decide +kernel)
theorem a710 : ∀ t, t < 710 → blk t = true := blk_ext 709 a709 (by decide +kernel)
theorem a711 : ∀ t, t < 711 → blk t = true := blk_ext 710 a710 (by decide +kernel)
theorem a712 : ∀ t, t < 712 → blk t = true := blk_ext 711 a711 (by decide +kernel)
theorem a713 : ∀ t, t < 713 → blk t = true := blk_ext 712 a712 (by decide +kernel)
theorem a714 : ∀ t, t < 714 → blk t = true := blk_ext 713 a713 (by decide +kernel)
theorem a715 : ∀ t, t < 715 → blk t = true := blk_ext 714 a714 (by decide +kernel)
theorem a716 : ∀ t, t < 716 → blk t = true := blk_ext 715 a715 (by decide +kernel)
theorem a717 : ∀ t, t < 717 → blk t = true := blk_ext 716 a716 (by decide +kernel)
theorem a718 : ∀ t, t < 718 → blk t = true := blk_ext 717 a717 (by decide +kernel)
theorem a719 : ∀ t, t < 719 → blk t = true := blk_ext 718 a718 (by decide +kernel)
theorem a720 : ∀ t, t < 720 → blk t = true := blk_ext 719 a719 (by decide +kernel)
theorem a721 : ∀ t, t < 721 → blk t = true := blk_ext 720 a720 (by decide +kernel)
theorem a722 : ∀ t, t < 722 → blk t = true := blk_ext 721 a721 (by decide +kernel)
theorem a723 : ∀ t, t < 723 → blk t = true := blk_ext 722 a722 (by decide +kernel)
theorem a724 : ∀ t, t < 724 → blk t = true := blk_ext 723 a723 (by decide +kernel)
theorem a725 : ∀ t, t < 725 → blk t = true := blk_ext 724 a724 (by decide +kernel)
theorem a726 : ∀ t, t < 726 → blk t = true := blk_ext 725 a725 (by decide +kernel)
theorem a727 : ∀ t, t < 727 → blk t = true := blk_ext 726 a726 (by decide +kernel)
theorem a728 : ∀ t, t < 728 → blk t = true := blk_ext 727 a727 (by decide +kernel)
theorem a729 : ∀ t, t < 729 → blk t = true := blk_ext 728 a728 (by decide +kernel)
theorem a730 : ∀ t, t < 730 → blk t = true := blk_ext 729 a729 (by decide +kernel)
theorem a731 : ∀ t, t < 731 → blk t = true := blk_ext 730 a730 (by decide +kernel)
theorem a732 : ∀ t, t < 732 → blk t = true := blk_ext 731 a731 (by decide +kernel)
theorem a733 : ∀ t, t < 733 → blk t = true := blk_ext 732 a732 (by decide +kernel)
theorem a734 : ∀ t, t < 734 → blk t = true := blk_ext 733 a733 (by decide +kernel)
theorem a735 : ∀ t, t < 735 → blk t = true := blk_ext 734 a734 (by decide +kernel)
theorem a736 : ∀ t, t < 736 → blk t = true := blk_ext 735 a735 (by decide +kernel)
theorem a737 : ∀ t, t < 737 → blk t = true := blk_ext 736 a736 (by decide +kernel)
theorem a738 : ∀ t, t < 738 → blk t = true := blk_ext 737 a737 (by decide +kernel)
theorem a739 : ∀ t, t < 739 → blk t = true := blk_ext 738 a738 (by decide +kernel)
theorem a740 : ∀ t, t < 740 → blk t = true := blk_ext 739 a739 (by decide +kernel)
theorem a741 : ∀ t, t < 741 → blk t = true := blk_ext 740 a740 (by decide +kernel)
theorem a742 : ∀ t, t < 742 → blk t = true := blk_ext 741 a741 (by decide +kernel)
theorem a743 : ∀ t, t < 743 → blk t = true := blk_ext 742 a742 (by decide +kernel)
theorem a744 : ∀ t, t < 744 → blk t = true := blk_ext 743 a743 (by decide +kernel)
theorem a745 : ∀ t, t < 745 → blk t = true := blk_ext 744 a744 (by decide +kernel)
theorem a746 : ∀ t, t < 746 → blk t = true := blk_ext 745 a745 (by decide +kernel)
theorem a747 : ∀ t, t < 747 → blk t = true := blk_ext 746 a746 (by decide +kernel)
theorem a748 : ∀ t, t < 748 → blk t = true := blk_ext 747 a747 (by decide +kernel)
theorem a749 : ∀ t, t < 749 → blk t = true := blk_ext 748 a748 (by decide +kernel)
theorem a750 : ∀ t, t < 750 → blk t = true := blk_ext 749 a749 (by decide +kernel)
theorem a751 : ∀ t, t < 751 → blk t = true := blk_ext 750 a750 (by decide +kernel)
theorem a752 : ∀ t, t < 752 → blk t = true := blk_ext 751 a751 (by decide +kernel)
theorem a753 : ∀ t, t < 753 → blk t = true := blk_ext 752 a752 (by decide +kernel)
theorem a754 : ∀ t, t < 754 → blk t = true := blk_ext 753 a753 (by decide +kernel)
theorem a755 : ∀ t, t < 755 → blk t = true := blk_ext 754 a754 (by decide +kernel)
theorem a756 : ∀ t, t < 756 → blk t = true := blk_ext 755 a755 (by decide +kernel)
theorem a757 : ∀ t, t < 757 → blk t = true := blk_ext 756 a756 (by decide +kernel)
theorem a758 : ∀ t, t < 758 → blk t = true := blk_ext 757 a757 (by decide +kernel)
theorem a759 : ∀ t, t < 759 → blk t = true := blk_ext 758 a758 (by decide +kernel)
theorem a760 : ∀ t, t < 760 → blk t = true := blk_ext 759 a759 (by decide +kernel)
theorem a761 : ∀ t, t < 761 → blk t = true := blk_ext 760 a760 (by decide +kernel)
theorem a762 : ∀ t, t < 762 → blk t = true := blk_ext 761 a761 (by decide +kernel)
theorem a763 : ∀ t, t < 763 → blk t = true := blk_ext 762 a762 (by decide +kernel)
theorem a764 : ∀ t, t < 764 → blk t = true := blk_ext 763 a763 (by decide +kernel)
theorem a765 : ∀ t, t < 765 → blk t = true := blk_ext 764 a764 (by decide +kernel)
theorem a766 : ∀ t, t < 766 → blk t = true := blk_ext 765 a765 (by decide +kernel)
theorem a767 : ∀ t, t < 767 → blk t = true := blk_ext 766 a766 (by decide +kernel)
theorem a768 : ∀ t, t < 768 → blk t = true := blk_ext 767 a767 (by decide +kernel)
theorem a769 : ∀ t, t < 769 → blk t = true := blk_ext 768 a768 (by decide +kernel)
theorem a770 : ∀ t, t < 770 → blk t = true := blk_ext 769 a769 (by decide +kernel)
theorem a771 : ∀ t, t < 771 → blk t = true := blk_ext 770 a770 (by decide +kernel)
theorem a772 : ∀ t, t < 772 → blk t = true := blk_ext 771 a771 (by decide +kernel)
theorem a773 : ∀ t, t < 773 → blk t = true := blk_ext 772 a772 (by decide +kernel)
theorem a774 : ∀ t, t < 774 → blk t = true := blk_ext 773 a773 (by decide +kernel)
theorem a775 : ∀ t, t < 775 → blk t = true := blk_ext 774 a774 (by decide +kernel)
theorem a776 : ∀ t, t < 776 → blk t = true := blk_ext 775 a775 (by decide +kernel)
theorem a777 : ∀ t, t < 777 → blk t = true := blk_ext 776 a776 (by decide +kernel)
theorem a778 : ∀ t, t < 778 → blk t = true := blk_ext 777 a777 (by decide +kernel)
theorem a779 : ∀ t, t < 779 → blk t = true := blk_ext 778 a778 (by decide +kernel)
theorem a780 : ∀ t, t < 780 → blk t = true := blk_ext 779 a779 (by decide +kernel)
theorem a781 : ∀ t, t < 781 → blk t = true := blk_ext 780 a780 (by decide +kernel)
theorem a782 : ∀ t, t < 782 → blk t = true := blk_ext 781 a781 (by decide +kernel)
theorem a783 : ∀ t, t < 783 → blk t = true := blk_ext 782 a782 (by decide +kernel)
theorem a784 : ∀ t, t < 784 → blk t = true := blk_ext 783 a783 (by decide +kernel)
theorem a785 : ∀ t, t < 785 → blk t = true := blk_ext 784 a784 (by decide +kernel)
theorem a786 : ∀ t, t < 786 → blk t = true := blk_ext 785 a785 (by decide +kernel)
theorem a787 : ∀ t, t < 787 → blk t = true := blk_ext 786 a786 (by decide +kernel)
theorem a788 : ∀ t, t < 788 → blk t = true := blk_ext 787 a787 (by decide +kernel)
theorem a789 : ∀ t, t < 789 → blk t = true := blk_ext 788 a788 (by decide +kernel)
theorem a790 : ∀ t, t < 790 → blk t = true := blk_ext 789 a789 (by decide +kernel)
theorem a791 : ∀ t, t < 791 → blk t = true := blk_ext 790 a790 (by decide +kernel)
theorem a792 : ∀ t, t < 792 → blk t = true := blk_ext 791 a791 (by decide +kernel)
theorem a793 : ∀ t, t < 793 → blk t = true := blk_ext 792 a792 (by decide +kernel)
theorem a794 : ∀ t, t < 794 → blk t = true := blk_ext 793 a793 (by decide +kernel)
theorem a795 : ∀ t, t < 795 → blk t = true := blk_ext 794 a794 (by decide +kernel)
theorem a796 : ∀ t, t < 796 → blk t = true := blk_ext 795 a795 (by decide +kernel)
theorem a797 : ∀ t, t < 797 → blk t = true := blk_ext 796 a796 (by decide +kernel)
theorem a798 : ∀ t, t < 798 → blk t = true := blk_ext 797 a797 (by decide +kernel)
theorem a799 : ∀ t, t < 799 → blk t = true := blk_ext 798 a798 (by decide +kernel)
theorem a800 : ∀ t, t < 800 → blk t = true := blk_ext 799 a799 (by decide +kernel)
theorem a801 : ∀ t, t < 801 → blk t = true := blk_ext 800 a800 (by decide +kernel)
theorem a802 : ∀ t, t < 802 → blk t = true := blk_ext 801 a801 (by decide +kernel)
theorem a803 : ∀ t, t < 803 → blk t = true := blk_ext 802 a802 (by decide +kernel)
theorem a804 : ∀ t, t < 804 → blk t = true := blk_ext 803 a803 (by decide +kernel)
theorem a805 : ∀ t, t < 805 → blk t = true := blk_ext 804 a804 (by decide +kernel)
theorem a806 : ∀ t, t < 806 → blk t = true := blk_ext 805 a805 (by decide +kernel)
theorem a807 : ∀ t, t < 807 → blk t = true := blk_ext 806 a806 (by decide +kernel)
theorem a808 : ∀ t, t < 808 → blk t = true := blk_ext 807 a807 (by decide +kernel)
theorem a809 : ∀ t, t < 809 → blk t = true := blk_ext 808 a808 (by decide +kernel)
theorem a810 : ∀ t, t < 810 → blk t = true := blk_ext 809 a809 (by decide +kernel)
theorem a811 : ∀ t, t < 811 → blk t = true := blk_ext 810 a810 (by decide +kernel)
theorem a812 : ∀ t, t < 812 → blk t = true := blk_ext 811 a811 (by decide +kernel)
theorem a813 : ∀ t, t < 813 → blk t = true := blk_ext 812 a812 (by decide +kernel)
theorem a814 : ∀ t, t < 814 → blk t = true := blk_ext 813 a813 (by decide +kernel)
theorem a815 : ∀ t, t < 815 → blk t = true := blk_ext 814 a814 (by decide +kernel)
theorem a816 : ∀ t, t < 816 → blk t = true := blk_ext 815 a815 (by decide +kernel)
theorem a817 : ∀ t, t < 817 → blk t = true := blk_ext 816 a816 (by decide +kernel)
theorem a818 : ∀ t, t < 818 → blk t = true := blk_ext 817 a817 (by decide +kernel)
theorem a819 : ∀ t, t < 819 → blk t = true := blk_ext 818 a818 (by decide +kernel)
theorem a820 : ∀ t, t < 820 → blk t = true := blk_ext 819 a819 (by decide +kernel)
theorem a821 : ∀ t, t < 821 → blk t = true := blk_ext 820 a820 (by decide +kernel)
theorem a822 : ∀ t, t < 822 → blk t = true := blk_ext 821 a821 (by decide +kernel)
theorem a823 : ∀ t, t < 823 → blk t = true := blk_ext 822 a822 (by decide +kernel)
theorem a824 : ∀ t, t < 824 → blk t = true := blk_ext 823 a823 (by decide +kernel)
theorem a825 : ∀ t, t < 825 → blk t = true := blk_ext 824 a824 (by decide +kernel)
theorem a826 : ∀ t, t < 826 → blk t = true := blk_ext 825 a825 (by decide +kernel)
theorem a827 : ∀ t, t < 827 → blk t = true := blk_ext 826 a826 (by decide +kernel)
theorem a828 : ∀ t, t < 828 → blk t = true := blk_ext 827 a827 (by decide +kernel)
theorem a829 : ∀ t, t < 829 → blk t = true := blk_ext 828 a828 (by decide +kernel)
theorem a830 : ∀ t, t < 830 → blk t = true := blk_ext 829 a829 (by decide +kernel)
theorem a831 : ∀ t, t < 831 → blk t = true := blk_ext 830 a830 (by decide +kernel)
theorem a832 : ∀ t, t < 832 → blk t = true := blk_ext 831 a831 (by decide +kernel)
theorem a833 : ∀ t, t < 833 → blk t = true := blk_ext 832 a832 (by decide +kernel)
theorem a834 : ∀ t, t < 834 → blk t = true := blk_ext 833 a833 (by decide +kernel)
theorem a835 : ∀ t, t < 835 → blk t = true := blk_ext 834 a834 (by decide +kernel)
theorem a836 : ∀ t, t < 836 → blk t = true := blk_ext 835 a835 (by decide +kernel)
theorem a837 : ∀ t, t < 837 → blk t = true := blk_ext 836 a836 (by decide +kernel)
theorem a838 : ∀ t, t < 838 → blk t = true := blk_ext 837 a837 (by decide +kernel)
theorem a839 : ∀ t, t < 839 → blk t = true := blk_ext 838 a838 (by decide +kernel)
theorem a840 : ∀ t, t < 840 → blk t = true := blk_ext 839 a839 (by decide +kernel)
theorem a841 : ∀ t, t < 841 → blk t = true := blk_ext 840 a840 (by decide +kernel)
theorem a842 : ∀ t, t < 842 → blk t = true := blk_ext 841 a841 (by decide +kernel)
theorem a843 : ∀ t, t < 843 → blk t = true := blk_ext 842 a842 (by decide +kernel)
theorem a844 : ∀ t, t < 844 → blk t = true := blk_ext 843 a843 (by decide +kernel)
theorem a845 : ∀ t, t < 845 → blk t = true := blk_ext 844 a844 (by decide +kernel)
theorem a846 : ∀ t, t < 846 → blk t = true := blk_ext 845 a845 (by decide +kernel)
theorem a847 : ∀ t, t < 847 → blk t = true := blk_ext 846 a846 (by decide +kernel)
theorem a848 : ∀ t, t < 848 → blk t = true := blk_ext 847 a847 (by decide +kernel)
theorem a849 : ∀ t, t < 849 → blk t = true := blk_ext 848 a848 (by decide +kernel)
theorem a850 : ∀ t, t < 850 → blk t = true := blk_ext 849 a849 (by decide +kernel)
theorem a851 : ∀ t, t < 851 → blk t = true := blk_ext 850 a850 (by decide +kernel)
theorem a852 : ∀ t, t < 852 → blk t = true := blk_ext 851 a851 (by decide +kernel)
theorem a853 : ∀ t, t < 853 → blk t = true := blk_ext 852 a852 (by decide +kernel)
theorem a854 : ∀ t, t < 854 → blk t = true := blk_ext 853 a853 (by decide +kernel)
theorem a855 : ∀ t, t < 855 → blk t = true := blk_ext 854 a854 (by decide +kernel)
theorem a856 : ∀ t, t < 856 → blk t = true := blk_ext 855 a855 (by decide +kernel)
theorem a857 : ∀ t, t < 857 → blk t = true := blk_ext 856 a856 (by decide +kernel)
theorem a858 : ∀ t, t < 858 → blk t = true := blk_ext 857 a857 (by decide +kernel)
theorem a859 : ∀ t, t < 859 → blk t = true := blk_ext 858 a858 (by decide +kernel)
theorem a860 : ∀ t, t < 860 → blk t = true := blk_ext 859 a859 (by decide +kernel)
theorem a861 : ∀ t, t < 861 → blk t = true := blk_ext 860 a860 (by decide +kernel)
theorem a862 : ∀ t, t < 862 → blk t = true := blk_ext 861 a861 (by decide +kernel)
theorem a863 : ∀ t, t < 863 → blk t = true := blk_ext 862 a862 (by decide +kernel)
theorem a864 : ∀ t, t < 864 → blk t = true := blk_ext 863 a863 (by decide +kernel)
theorem a865 : ∀ t, t < 865 → blk t = true := blk_ext 864 a864 (by decide +kernel)
theorem a866 : ∀ t, t < 866 → blk t = true := blk_ext 865 a865 (by decide +kernel)
theorem a867 : ∀ t, t < 867 → blk t = true := blk_ext 866 a866 (by decide +kernel)
theorem a868 : ∀ t, t < 868 → blk t = true := blk_ext 867 a867 (by decide +kernel)
theorem a869 : ∀ t, t < 869 → blk t = true := blk_ext 868 a868 (by decide +kernel)
theorem a870 : ∀ t, t < 870 → blk t = true := blk_ext 869 a869 (by decide +kernel)
theorem a871 : ∀ t, t < 871 → blk t = true := blk_ext 870 a870 (by decide +kernel)
theorem a872 : ∀ t, t < 872 → blk t = true := blk_ext 871 a871 (by decide +kernel)
theorem a873 : ∀ t, t < 873 → blk t = true := blk_ext 872 a872 (by decide +kernel)
theorem a874 : ∀ t, t < 874 → blk t = true := blk_ext 873 a873 (by decide +kernel)
theorem a875 : ∀ t, t < 875 → blk t = true := blk_ext 874 a874 (by decide +kernel)
theorem a876 : ∀ t, t < 876 → blk t = true := blk_ext 875 a875 (by decide +kernel)
theorem a877 : ∀ t, t < 877 → blk t = true := blk_ext 876 a876 (by decide +kernel)
theorem a878 : ∀ t, t < 878 → blk t = true := blk_ext 877 a877 (by decide +kernel)
theorem a879 : ∀ t, t < 879 → blk t = true := blk_ext 878 a878 (by decide +kernel)
theorem a880 : ∀ t, t < 880 → blk t = true := blk_ext 879 a879 (by decide +kernel)
theorem a881 : ∀ t, t < 881 → blk t = true := blk_ext 880 a880 (by decide +kernel)
theorem a882 : ∀ t, t < 882 → blk t = true := blk_ext 881 a881 (by decide +kernel)
theorem a883 : ∀ t, t < 883 → blk t = true := blk_ext 882 a882 (by decide +kernel)
theorem a884 : ∀ t, t < 884 → blk t = true := blk_ext 883 a883 (by decide +kernel)
theorem a885 : ∀ t, t < 885 → blk t = true := blk_ext 884 a884 (by decide +kernel)
theorem a886 : ∀ t, t < 886 → blk t = true := blk_ext 885 a885 (by decide +kernel)
theorem a887 : ∀ t, t < 887 → blk t = true := blk_ext 886 a886 (by decide +kernel)
theorem a888 : ∀ t, t < 888 → blk t = true := blk_ext 887 a887 (by decide +kernel)
theorem a889 : ∀ t, t < 889 → blk t = true := blk_ext 888 a888 (by decide +kernel)
theorem a890 : ∀ t, t < 890 → blk t = true := blk_ext 889 a889 (by decide +kernel)
theorem a891 : ∀ t, t < 891 → blk t = true := blk_ext 890 a890 (by decide +kernel)
theorem a892 : ∀ t, t < 892 → blk t = true := blk_ext 891 a891 (by decide +kernel)
theorem a893 : ∀ t, t < 893 → blk t = true := blk_ext 892 a892 (by decide +kernel)
theorem a894 : ∀ t, t < 894 → blk t = true := blk_ext 893 a893 (by decide +kernel)
theorem a895 : ∀ t, t < 895 → blk t = true := blk_ext 894 a894 (by decide +kernel)
theorem a896 : ∀ t, t < 896 → blk t = true := blk_ext 895 a895 (by decide +kernel)
theorem a897 : ∀ t, t < 897 → blk t = true := blk_ext 896 a896 (by decide +kernel)
theorem a898 : ∀ t, t < 898 → blk t = true := blk_ext 897 a897 (by decide +kernel)
theorem a899 : ∀ t, t < 899 → blk t = true := blk_ext 898 a898 (by decide +kernel)
theorem a900 : ∀ t, t < 900 → blk t = true := blk_ext 899 a899 (by decide +kernel)
theorem a901 : ∀ t, t < 901 → blk t = true := blk_ext 900 a900 (by decide +kernel)
theorem a902 : ∀ t, t < 902 → blk t = true := blk_ext 901 a901 (by decide +kernel)
theorem a903 : ∀ t, t < 903 → blk t = true := blk_ext 902 a902 (by decide +kernel)
theorem a904 : ∀ t, t < 904 → blk t = true := blk_ext 903 a903 (by decide +kernel)
theorem a905 : ∀ t, t < 905 → blk t = true := blk_ext 904 a904 (by decide +kernel)
theorem a906 : ∀ t, t < 906 → blk t = true := blk_ext 905 a905 (by decide +kernel)
theorem a907 : ∀ t, t < 907 → blk t = true := blk_ext 906 a906 (by decide +kernel)
theorem a908 : ∀ t, t < 908 → blk t = true := blk_ext 907 a907 (by decide +kernel)
theorem a909 : ∀ t, t < 909 → blk t = true := blk_ext 908 a908 (by decide +kernel)
theorem a910 : ∀ t, t < 910 → blk t = true := blk_ext 909 a909 (by decide +kernel)
theorem a911 : ∀ t, t < 911 → blk t = true := blk_ext 910 a910 (by decide +kernel)
theorem a912 : ∀ t, t < 912 → blk t = true := blk_ext 911 a911 (by decide +kernel)
theorem a913 : ∀ t, t < 913 → blk t = true := blk_ext 912 a912 (by decide +kernel)
theorem a914 : ∀ t, t < 914 → blk t = true := blk_ext 913 a913 (by decide +kernel)
theorem a915 : ∀ t, t < 915 → blk t = true := blk_ext 914 a914 (by decide +kernel)
theorem a916 : ∀ t, t < 916 → blk t = true := blk_ext 915 a915 (by decide +kernel)
theorem a917 : ∀ t, t < 917 → blk t = true := blk_ext 916 a916 (by decide +kernel)
theorem a918 : ∀ t, t < 918 → blk t = true := blk_ext 917 a917 (by decide +kernel)
theorem a919 : ∀ t, t < 919 → blk t = true := blk_ext 918 a918 (by decide +kernel)
theorem a920 : ∀ t, t < 920 → blk t = true := blk_ext 919 a919 (by decide +kernel)
theorem a921 : ∀ t, t < 921 → blk t = true := blk_ext 920 a920 (by decide +kernel)
theorem a922 : ∀ t, t < 922 → blk t = true := blk_ext 921 a921 (by decide +kernel)
theorem a923 : ∀ t, t < 923 → blk t = true := blk_ext 922 a922 (by decide +kernel)
theorem a924 : ∀ t, t < 924 → blk t = true := blk_ext 923 a923 (by decide +kernel)
theorem a925 : ∀ t, t < 925 → blk t = true := blk_ext 924 a924 (by decide +kernel)
theorem a926 : ∀ t, t < 926 → blk t = true := blk_ext 925 a925 (by decide +kernel)
theorem a927 : ∀ t, t < 927 → blk t = true := blk_ext 926 a926 (by decide +kernel)
theorem a928 : ∀ t, t < 928 → blk t = true := blk_ext 927 a927 (by decide +kernel)
theorem a929 : ∀ t, t < 929 → blk t = true := blk_ext 928 a928 (by decide +kernel)
theorem a930 : ∀ t, t < 930 → blk t = true := blk_ext 929 a929 (by decide +kernel)
theorem a931 : ∀ t, t < 931 → blk t = true := blk_ext 930 a930 (by decide +kernel)
theorem a932 : ∀ t, t < 932 → blk t = true := blk_ext 931 a931 (by decide +kernel)
theorem a933 : ∀ t, t < 933 → blk t = true := blk_ext 932 a932 (by decide +kernel)
theorem a934 : ∀ t, t < 934 → blk t = true := blk_ext 933 a933 (by decide +kernel)
theorem a935 : ∀ t, t < 935 → blk t = true := blk_ext 934 a934 (by decide +kernel)
theorem a936 : ∀ t, t < 936 → blk t = true := blk_ext 935 a935 (by decide +kernel)
theorem a937 : ∀ t, t < 937 → blk t = true := blk_ext 936 a936 (by decide +kernel)
theorem a938 : ∀ t, t < 938 → blk t = true := blk_ext 937 a937 (by decide +kernel)
theorem a939 : ∀ t, t < 939 → blk t = true := blk_ext 938 a938 (by decide +kernel)
theorem a940 : ∀ t, t < 940 → blk t = true := blk_ext 939 a939 (by decide +kernel)
theorem a941 : ∀ t, t < 941 → blk t = true := blk_ext 940 a940 (by decide +kernel)
theorem a942 : ∀ t, t < 942 → blk t = true := blk_ext 941 a941 (by decide +kernel)
theorem a943 : ∀ t, t < 943 → blk t = true := blk_ext 942 a942 (by decide +kernel)
theorem a944 : ∀ t, t < 944 → blk t = true := blk_ext 943 a943 (by decide +kernel)
theorem a945 : ∀ t, t < 945 → blk t = true := blk_ext 944 a944 (by decide +kernel)
theorem a946 : ∀ t, t < 946 → blk t = true := blk_ext 945 a945 (by decide +kernel)
theorem a947 : ∀ t, t < 947 → blk t = true := blk_ext 946 a946 (by decide +kernel)
theorem a948 : ∀ t, t < 948 → blk t = true := blk_ext 947 a947 (by decide +kernel)
theorem a949 : ∀ t, t < 949 → blk t = true := blk_ext 948 a948 (by decide +kernel)
theorem a950 : ∀ t, t < 950 → blk t = true := blk_ext 949 a949 (by decide +kernel)
theorem a951 : ∀ t, t < 951 → blk t = true := blk_ext 950 a950 (by decide +kernel)
theorem a952 : ∀ t, t < 952 → blk t = true := blk_ext 951 a951 (by decide +kernel)
theorem a953 : ∀ t, t < 953 → blk t = true := blk_ext 952 a952 (by decide +kernel)
theorem a954 : ∀ t, t < 954 → blk t = true := blk_ext 953 a953 (by decide +kernel)
theorem a955 : ∀ t, t < 955 → blk t = true := blk_ext 954 a954 (by decide +kernel)
theorem a956 : ∀ t, t < 956 → blk t = true := blk_ext 955 a955 (by decide +kernel)
theorem a957 : ∀ t, t < 957 → blk t = true := blk_ext 956 a956 (by decide +kernel)
theorem a958 : ∀ t, t < 958 → blk t = true := blk_ext 957 a957 (by decide +kernel)
theorem a959 : ∀ t, t < 959 → blk t = true := blk_ext 958 a958 (by decide +kernel)
theorem a960 : ∀ t, t < 960 → blk t = true := blk_ext 959 a959 (by decide +kernel)
theorem a961 : ∀ t, t < 961 → blk t = true := blk_ext 960 a960 (by decide +kernel)
theorem a962 : ∀ t, t < 962 → blk t = true := blk_ext 961 a961 (by decide +kernel)
theorem a963 : ∀ t, t < 963 → blk t = true := blk_ext 962 a962 (by decide +kernel)
theorem a964 : ∀ t, t < 964 → blk t = true := blk_ext 963 a963 (by decide +kernel)
theorem a965 : ∀ t, t < 965 → blk t = true := blk_ext 964 a964 (by decide +kernel)
theorem a966 : ∀ t, t < 966 → blk t = true := blk_ext 965 a965 (by decide +kernel)
theorem a967 : ∀ t, t < 967 → blk t = true := blk_ext 966 a966 (by decide +kernel)
theorem a968 : ∀ t, t < 968 → blk t = true := blk_ext 967 a967 (by decide +kernel)
theorem a969 : ∀ t, t < 969 → blk t = true := blk_ext 968 a968 (by decide +kernel)
theorem a970 : ∀ t, t < 970 → blk t = true := blk_ext 969 a969 (by decide +kernel)
theorem a971 : ∀ t, t < 971 → blk t = true := blk_ext 970 a970 (by decide +kernel)
theorem a972 : ∀ t, t < 972 → blk t = true := blk_ext 971 a971 (by decide +kernel)
theorem a973 : ∀ t, t < 973 → blk t = true := blk_ext 972 a972 (by decide +kernel)
theorem a974 : ∀ t, t < 974 → blk t = true := blk_ext 973 a973 (by decide +kernel)
theorem a975 : ∀ t, t < 975 → blk t = true := blk_ext 974 a974 (by decide +kernel)
theorem a976 : ∀ t, t < 976 → blk t = true := blk_ext 975 a975 (by decide +kernel)
theorem a977 : ∀ t, t < 977 → blk t = true := blk_ext 976 a976 (by decide +kernel)
theorem a978 : ∀ t, t < 978 → blk t = true := blk_ext 977 a977 (by decide +kernel)
theorem a979 : ∀ t, t < 979 → blk t = true := blk_ext 978 a978 (by decide +kernel)
theorem a980 : ∀ t, t < 980 → blk t = true := blk_ext 979 a979 (by decide +kernel)
theorem a981 : ∀ t, t < 981 → blk t = true := blk_ext 980 a980 (by decide +kernel)
theorem a982 : ∀ t, t < 982 → blk t = true := blk_ext 981 a981 (by decide +kernel)
theorem a983 : ∀ t, t < 983 → blk t = true := blk_ext 982 a982 (by decide +kernel)
theorem a984 : ∀ t, t < 984 → blk t = true := blk_ext 983 a983 (by decide +kernel)
theorem a985 : ∀ t, t < 985 → blk t = true := blk_ext 984 a984 (by decide +kernel)
theorem a986 : ∀ t, t < 986 → blk t = true := blk_ext 985 a985 (by decide +kernel)
theorem a987 : ∀ t, t < 987 → blk t = true := blk_ext 986 a986 (by decide +kernel)
theorem a988 : ∀ t, t < 988 → blk t = true := blk_ext 987 a987 (by decide +kernel)
theorem a989 : ∀ t, t < 989 → blk t = true := blk_ext 988 a988 (by decide +kernel)
theorem a990 : ∀ t, t < 990 → blk t = true := blk_ext 989 a989 (by decide +kernel)
theorem a991 : ∀ t, t < 991 → blk t = true := blk_ext 990 a990 (by decide +kernel)
theorem a992 : ∀ t, t < 992 → blk t = true := blk_ext 991 a991 (by decide +kernel)
theorem a993 : ∀ t, t < 993 → blk t = true := blk_ext 992 a992 (by decide +kernel)
theorem a994 : ∀ t, t < 994 → blk t = true := blk_ext 993 a993 (by decide +kernel)
theorem a995 : ∀ t, t < 995 → blk t = true := blk_ext 994 a994 (by decide +kernel)
theorem a996 : ∀ t, t < 996 → blk t = true := blk_ext 995 a995 (by decide +kernel)
theorem a997 : ∀ t, t < 997 → blk t = true := blk_ext 996 a996 (by decide +kernel)
theorem a998 : ∀ t, t < 998 → blk t = true := blk_ext 997 a997 (by decide +kernel)
theorem a999 : ∀ t, t < 999 → blk t = true := blk_ext 998 a998 (by decide +kernel)
theorem a1000 : ∀ t, t < 1000 → blk t = true := blk_ext 999 a999 (by decide +kernel)
theorem a1001 : ∀ t, t < 1001 → blk t = true := blk_ext 1000 a1000 (by decide +kernel)
theorem a1002 : ∀ t, t < 1002 → blk t = true := blk_ext 1001 a1001 (by decide +kernel)
theorem a1003 : ∀ t, t < 1003 → blk t = true := blk_ext 1002 a1002 (by decide +kernel)
theorem a1004 : ∀ t, t < 1004 → blk t = true := blk_ext 1003 a1003 (by decide +kernel)
theorem a1005 : ∀ t, t < 1005 → blk t = true := blk_ext 1004 a1004 (by decide +kernel)
theorem a1006 : ∀ t, t < 1006 → blk t = true := blk_ext 1005 a1005 (by decide +kernel)
theorem a1007 : ∀ t, t < 1007 → blk t = true := blk_ext 1006 a1006 (by decide +kernel)
theorem a1008 : ∀ t, t < 1008 → blk t = true := blk_ext 1007 a1007 (by decide +kernel)
theorem a1009 : ∀ t, t < 1009 → blk t = true := blk_ext 1008 a1008 (by decide +kernel)
theorem a1010 : ∀ t, t < 1010 → blk t = true := blk_ext 1009 a1009 (by decide +kernel)
theorem a1011 : ∀ t, t < 1011 → blk t = true := blk_ext 1010 a1010 (by decide +kernel)
theorem a1012 : ∀ t, t < 1012 → blk t = true := blk_ext 1011 a1011 (by decide +kernel)
theorem a1013 : ∀ t, t < 1013 → blk t = true := blk_ext 1012 a1012 (by decide +kernel)
theorem a1014 : ∀ t, t < 1014 → blk t = true := blk_ext 1013 a1013 (by decide +kernel)
theorem a1015 : ∀ t, t < 1015 → blk t = true := blk_ext 1014 a1014 (by decide +kernel)
theorem a1016 : ∀ t, t < 1016 → blk t = true := blk_ext 1015 a1015 (by decide +kernel)
theorem a1017 : ∀ t, t < 1017 → blk t = true := blk_ext 1016 a1016 (by decide +kernel)
theorem a1018 : ∀ t, t < 1018 → blk t = true := blk_ext 1017 a1017 (by decide +kernel)
theorem a1019 : ∀ t, t < 1019 → blk t = true := blk_ext 1018 a1018 (by decide +kernel)
theorem a1020 : ∀ t, t < 1020 → blk t = true := blk_ext 1019 a1019 (by decide +kernel)
theorem a1021 : ∀ t, t < 1021 → blk t = true := blk_ext 1020 a1020 (by decide +kernel)
theorem a1022 : ∀ t, t < 1022 → blk t = true := blk_ext 1021 a1021 (by decide +kernel)
theorem a1023 : ∀ t, t < 1023 → blk t = true := blk_ext 1022 a1022 (by decide +kernel)
theorem a1024 : ∀ t, t < 1024 → blk t = true := blk_ext 1023 a1023 (by decide +kernel)

theorem all_blocks (n : ℕ) (h3 : n % 4 = 3) (hN : n < 16777216) : ∃ s, T^[s] n < n := by
  have hq : n = 3 + 4 * ((n - 3) / 4) := by omega
  generalize (n - 3) / 4 = q at hq
  have hp : (2 : ℕ) ^ 12 = 4096 := by norm_num
  have hblk := a1024 (q / 4096) (by omega)
  unfold blk at hblk
  have hs := batch_sound 12 _ (by omega) (by rw [hp]; omega) hblk (q % 4096)
    (by rw [hp]; exact Nat.mod_lt _ (by norm_num))
  have hn : 3 + 16384 * (q / 4096) + 4 * (q % 4096) = n := by omega
  rw [hn] at hs
  exact hs

end CV

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2.H1 := by
  intro n h2 hN
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact ⟨1, by rw [Function.iterate_one, CV.step_even he]; omega⟩
  · by_cases h4 : n % 4 = 1
    · obtain ⟨j, hj⟩ := CV.Titer_is_iterate 2 n
      refine ⟨j, ?_⟩
      rw [hj, Function.iterate_succ_apply, Function.iterate_one]
      exact CV.T2_lt n h4 (by omega)
    · obtain ⟨s, hs⟩ := CV.all_blocks n (by omega) hN
      obtain ⟨j, hj⟩ := CV.Titer_is_iterate s n
      exact ⟨j, by rw [hj]; exact hs⟩
