import FormalConjectures.Wikipedia.CollatzConjecture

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

/- The residue sieve: the first `j` steps only see the residue modulo `2 ^ j`. -/

/-- adding an even number does not change the branch taken -/
lemma T_add (x a : ℕ) : T (x + 2 * a) = T x + (if x % 2 = 0 then a else 3 * a) := by
  unfold T
  split_ifs <;> omega

lemma Titer_add (j : ℕ) : ∀ x w : ℕ, ∃ c : ℕ,
    T^[j] (x + 2 ^ j * w) = T^[j] x + c * w ∧ c * x ≤ 2 ^ j * T^[j] x := by
  induction j with
  | zero => intro x w; exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    intro x w
    have key : T^[j + 1] (x + 2 ^ (j + 1) * w)
        = T^[j] (T x + 2 ^ j * ((if x % 2 = 0 then 1 else 3) * w)) := by
      rw [Function.iterate_succ_apply, show x + 2 ^ (j + 1) * w = x + 2 * (2 ^ j * w) by ring, T_add]
      split_ifs
      · congr 1; ring
      · congr 1; ring
    obtain ⟨c, hc, hb⟩ := ih (T x) ((if x % 2 = 0 then 1 else 3) * w)
    refine ⟨c * (if x % 2 = 0 then 1 else 3), ?_, ?_⟩
    · rw [key, hc, Function.iterate_succ_apply]; ring
    · rw [Function.iterate_succ_apply]
      have h2 : (if x % 2 = 0 then 1 else 3) * x ≤ 2 * T x := by
        unfold T
        split_ifs <;> omega
      calc c * (if x % 2 = 0 then 1 else 3) * x
          = c * ((if x % 2 = 0 then 1 else 3) * x) := by ring
        _ ≤ c * (2 * T x) := Nat.mul_le_mul_left c h2
        _ = 2 * (c * T x) := by ring
        _ ≤ 2 * (2 ^ j * T^[j] (T x)) := Nat.mul_le_mul_left 2 hb
        _ = 2 ^ (j + 1) * T^[j] (T x) := by ring

/-- If the orbit of `r` is below `r` after `j ≤ k` steps, so is the orbit of every `r + 2 ^ k * m`. -/
lemma class_descent (k j r m : ℕ) (hjk : j ≤ k) (hr : T^[j] r < r) :
    T^[j] (r + 2 ^ k * m) < r + 2 ^ k * m := by
  obtain ⟨c, hc, hb⟩ := Titer_add j r (2 ^ (k - j) * m)
  have hk : 2 ^ k * m = 2 ^ j * (2 ^ (k - j) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
  rw [hk, hc]
  have hp : 0 < 2 ^ j := by positivity
  have hcr : c * r < 2 ^ j * r := lt_of_le_of_lt hb ((Nat.mul_lt_mul_left hp).mpr hr)
  have hc' : c < 2 ^ j := Nat.lt_of_mul_lt_mul_right hcr
  exact Nat.add_lt_add_of_lt_of_le hr (Nat.mul_le_mul_right _ hc'.le)

/-- one shortcut step with built-in operations -/
def nxtR (x : ℕ) : ℕ :=
  cond (Nat.beq (Nat.mod x (nat_lit 2)) (nat_lit 0)) (Nat.div x (nat_lit 2))
    (Nat.div (Nat.add (Nat.mul (nat_lit 3) x) (nat_lit 1)) (nat_lit 2))

lemma nxtR_eq (x : ℕ) : nxtR x = T x := by
  have e : nxtR x = cond (Nat.beq (x % 2) 0) (x / 2) ((3 * x + 1) / 2) := rfl
  rw [e]
  unfold T
  by_cases h : x % 2 = 0
  · rw [if_pos h, h]; rfl
  · rw [if_neg h]
    have hb : Nat.beq (x % 2) 0 = false := by
      cases hh : Nat.beq (x % 2) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) h
    rw [hb]; rfl

/-- does the orbit of `r`, currently at `x`, go below `r` within `f` more steps? -/
def deadF : ℕ → ℕ → ℕ → Bool
  | 0, x, r => Nat.blt x r
  | f + 1, x, r => cond (Nat.blt x r) true (deadF f (nxtR x) r)

lemma blt_lt {x r : ℕ} (h : Nat.blt x r = true) : x < r := by simpa [Nat.blt_eq] using h

lemma deadF_sound : ∀ (f t x r : ℕ), x = T^[t] r → deadF f x r = true →
    ∃ j, j ≤ t + f ∧ T^[j] r < r := by
  intro f
  induction f with
  | zero =>
    intro t x r hx h
    rw [deadF] at h
    exact ⟨t, by omega, by rw [← hx]; exact blt_lt h⟩
  | succ f ih =>
    intro t x r hx h
    rw [deadF] at h
    cases hb : Nat.blt x r
    · rw [hb, cond_false] at h
      obtain ⟨j, hj, hlt⟩ := ih (t + 1) (nxtR x) r
        (by rw [nxtR_eq, hx, Function.iterate_succ_apply']) h
      exact ⟨j, by omega, hlt⟩
    · exact ⟨t, by omega, by rw [← hx]; exact blt_lt hb⟩

/-- Walk over the `c` residues `r, r + 4, …`: each one is the head of the sorted list of survivors,
or its own orbit drops below it within 16 steps. -/
def walk : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | c + 1, r, [] => cond (deadF 16 r r) (walk c (Nat.add r (nat_lit 4)) []) false
  | c + 1, r, s :: l =>
      cond (Nat.beq r s) (walk c (Nat.add r (nat_lit 4)) l)
        (cond (deadF 16 r r) (walk c (Nat.add r (nat_lit 4)) (s :: l)) false)

lemma walk_sound : ∀ (c r : ℕ) (l : List ℕ), walk c r l = true →
    ∀ i < c, deadF 16 (r + 4 * i) (r + 4 * i) = true ∨ (r + 4 * i) ∈ l := by
  intro c
  induction c with
  | zero => intro r l _ i hi; omega
  | succ c ih =>
    intro r l h i hi
    have step : ∀ l' : List ℕ, walk c (r + 4) l' = true → 0 < i →
        deadF 16 (r + 4 * i) (r + 4 * i) = true ∨ (r + 4 * i) ∈ l' := by
      intro l' h' hpos
      have := ih (r + 4) l' h' (i - 1) (by omega)
      have e : r + 4 + 4 * (i - 1) = r + 4 * i := by omega
      rw [e] at this
      exact this
    cases l with
    | nil =>
      rw [walk] at h
      cases hd : deadF 16 r r
      · rw [hd, cond_false] at h; exact absurd h (by decide)
      · rw [hd, cond_true] at h
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · left; simpa using hd
        · exact step [] h hpos
    | cons s l =>
      rw [walk] at h
      cases hb : Nat.beq r s
      · rw [hb, cond_false] at h
        cases hd : deadF 16 r r
        · rw [hd, cond_false] at h; exact absurd h (by decide)
        · rw [hd, cond_true] at h
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · left; simpa using hd
          · exact step (s :: l) h hpos
      · rw [hb, cond_true] at h
        have hrs : r = s := Nat.eq_of_beq_eq_true hb
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · right; simp [hrs]
        · rcases step l h hpos with hdd | hm
          · left; exact hdd
          · right; exact List.mem_cons_of_mem _ hm

/-- the `2 ^ k` numbers `b, b + 65536, b + 2 * 65536, …` all drop below themselves -/
def batchS (k b : ℕ) : Bool :=
  runR (onesC k) (onesC k * 9223372036854775808) (onesC k * 18410715276690587648)
    (b * onesC k + 65536 * idxC k - onesC k + onesC k * 9223372036854775808) 120
    (b * onesC k + 65536 * idxC k)

theorem batchS_sound (k b : ℕ) (hb : 0 < b) (hb' : b + 65536 * 2 ^ k ≤ 9223372036854775808)
    (h : batchS k b = true) : ∀ i < 2 ^ k, ∃ s, T^[s] (b + 65536 * i) < b + 65536 * i := by
  have e1 : onesC k * 9223372036854775808 = pack (fun _ => 9223372036854775808) (2 ^ k) := by
    rw [onesC_eq, pack_mul]
  have eG : onesC k * 18410715276690587648 = pack (fun _ => 18410715276690587648) (2 ^ k) := by
    rw [onesC_eq, pack_mul]
  have e2 : b * onesC k + 65536 * idxC k = pack (fun i => b + 65536 * i) (2 ^ k) := by
    rw [onesC_eq, idxC_eq, mul_comm b, mul_comm 65536, pack_mul, pack_mul, pack_add]
    exact pack_congr (fun i _ => by ring)
  have e3 : b * onesC k + 65536 * idxC k - onesC k + onesC k * 9223372036854775808
      = pack (fun i => b + 65536 * i - 1 + 9223372036854775808) (2 ^ k) := by
    rw [e1, e2, onesC_eq, pack_sub (fun i _ => by omega), pack_add]
  unfold batchS at h
  rw [e3, e1, eG, e2, onesC_eq] at h
  refine runR_sound (2 ^ k) (fun i => b + 65536 * i) (fun i hi => ⟨by omega, by omega⟩) 120 0 _ ?_ ?_ h
  · intro i hi
    simp only [B]
    omega
  · intro i hi
    exact ⟨fun _ => rfl, fun hc => by omega⟩

/-- both batches of the residue `r` modulo `65536`: the multiples `m < 4096` and `4096 ≤ m < 4608` -/
def pairOK (r : ℕ) : Bool := cond (batchS 12 r) (batchS 9 (Nat.add r (nat_lit 268435456))) false

lemma pairOK_sound (r m : ℕ) (hr : 0 < r) (hr' : r < 65536) (hm : m < 4608) (h : pairOK r = true) :
    ∃ s, T^[s] (r + 65536 * m) < r + 65536 * m := by
  unfold pairOK at h
  cases hA : batchS 12 r
  · rw [hA, cond_false] at h; exact absurd h (by decide)
  · rw [hA, cond_true] at h
    have hB : batchS 9 (r + 268435456) = true := h
    by_cases hlt : m < 4096
    · exact batchS_sound 12 r hr (by norm_num; omega) hA m (by norm_num; exact hlt)
    · have hs := batchS_sound 9 (r + 268435456) (by omega) (by norm_num; omega) hB (m - 4096)
        (by norm_num; omega)
      have e : r + 268435456 + 65536 * (m - 4096) = r + 65536 * m := by omega
      rw [e] at hs
      exact hs

/-- every residue in the list passes both batches -/
def AllOK (l : List ℕ) : Prop := ∀ x ∈ l, pairOK x = true

lemma nil_ok : AllOK [] := fun _ hx => absurd hx List.not_mem_nil

lemma cons_ok (r : ℕ) (l : List ℕ) (hl : AllOK l) (hr : pairOK r = true) : AllOK (r :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact hr
  · exact hl x h

/-- Every `n = 3 mod 4` whose residue modulo `65536` is `r0 + 4 * i` with `i < c` drops below itself,
given the walk over these residues and the batches of the survivors `l`. -/
theorem sieve_part (c r0 : ℕ) (l : List ℕ) (hr0 : r0 % 4 = 3) (hw : walk c r0 l = true)
    (hl : AllOK l) (r m i : ℕ) (hi : i < c) (hri : r = r0 + 4 * i)
    (hr : r < 65536) (hm : m < 4608) : ∃ s, T^[s] (r + 65536 * m) < r + 65536 * m := by
  have hpos : 0 < r := by omega
  rcases walk_sound c r0 l hw i hi with hd | hmem
  · rw [← hri] at hd
    obtain ⟨j, hj, hlt⟩ := deadF_sound 16 0 r r rfl hd
    have := class_descent 16 j r m (by omega) hlt
    norm_num at this
    exact ⟨j, this⟩
  · rw [← hri] at hmem
    exact pairOK_sound r m hpos hr hm (hl r hmem)

lemma T2_lt (n : ℕ) (h : n % 4 = 1) (h1 : 1 < n) : T (T n) < n := by
  unfold T
  split_ifs <;> omega

theorem test_small : pairOK 27 = true := by decide +kernel

end CV
