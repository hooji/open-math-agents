import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2

-- Step H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2
-- Credit: @hooji

/-!
Every `n` with `2 < n < 301989888` has a smaller Collatz iterate.

Even `n` and `n = 1 mod 4` drop within three steps. For `n = 3 mod 4` write `n = r + 65536 * m`.

* The first `j` steps of the shortcut map `x ↦ x / 2` or `(3 x + 1) / 2` only see the residue modulo `2 ^ j`
  (`Titer_add`), so if `r` itself drops below `r` within 16 steps, every `n` in its class drops too
  (`class_descent`). A scalar walk over the residues checks this for all classes but 2114 (`walk`).
* For each of the 2114 surviving classes the kernel checks the `4608` numbers `r + 65536 * m` directly. A batch
  is one natural number holding up to 4096 values in 64-bit lanes; the map is applied to all lanes at once with
  a few additions, subtractions, multiplications, divisions and bitwise ANDs of big numbers, and a lane is set
  to zero once its value is below its start. A batch is accepted when the whole number is zero. Namespace `CV`
  proves that these operations do what is claimed lane by lane (`runR_sound`, `batchS_sound`).

The surviving classes are checked one after another inside eight proofs (`blk7` down to `blk0`), which keeps the
memory use of the kernel low.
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

/- The survivors modulo `65536`, largest first: `s t` holds the `t` largest ones in increasing order. -/

def s0 : List ℕ := []
def s1 : List ℕ := 65535 :: s0
def s2 : List ℕ := 65531 :: s1
def s3 : List ℕ := 65519 :: s2
def s4 : List ℕ := 65471 :: s3
def s5 : List ℕ := 65383 :: s4
def s6 : List ℕ := 65307 :: s5
def s7 : List ℕ := 65279 :: s6
def s8 : List ℕ := 65263 :: s7
def s9 : List ℕ := 65231 :: s8
def s10 : List ℕ := 65215 :: s9
def s11 : List ℕ := 65151 :: s10
def s12 : List ℕ := 65071 :: s11
def s13 : List ℕ := 65055 :: s12
def s14 : List ℕ := 65051 :: s13
def s15 : List ℕ := 65023 :: s14
def s16 : List ℕ := 64991 :: s15
def s17 : List ℕ := 64959 :: s16
def s18 : List ℕ := 64927 :: s17
def s19 : List ℕ := 64895 :: s18
def s20 : List ℕ := 64815 :: s19
def s21 : List ℕ := 64795 :: s20
def s22 : List ℕ := 64767 :: s21
def s23 : List ℕ := 64763 :: s22
def s24 : List ℕ := 64751 :: s23
def s25 : List ℕ := 64703 :: s24
def s26 : List ℕ := 64679 :: s25
def s27 : List ℕ := 64671 :: s26
def s28 : List ℕ := 64639 :: s27
def s29 : List ℕ := 64623 :: s28
def s30 : List ℕ := 64615 :: s29
def s31 : List ℕ := 64575 :: s30
def s32 : List ℕ := 64543 :: s31
def s33 : List ℕ := 64511 :: s32
def s34 : List ℕ := 64495 :: s33
def s35 : List ℕ := 64383 :: s34
def s36 : List ℕ := 64359 :: s35
def s37 : List ℕ := 64319 :: s36
def s38 : List ℕ := 64283 :: s37
def s39 : List ℕ := 64255 :: s38
def s40 : List ℕ := 64239 :: s39
def s41 : List ℕ := 64231 :: s40
def s42 : List ℕ := 64191 :: s41
def s43 : List ℕ := 64155 :: s42
def s44 : List ℕ := 64127 :: s43
def s45 : List ℕ := 64111 :: s44
def s46 : List ℕ := 64103 :: s45
def s47 : List ℕ := 63999 :: s46
def s48 : List ℕ := 63983 :: s47
def s49 : List ℕ := 63967 :: s48
def s50 : List ℕ := 63935 :: s49
def s51 : List ℕ := 63899 :: s50
def s52 : List ℕ := 63871 :: s51
def s53 : List ℕ := 63847 :: s52
def s54 : List ℕ := 63815 :: s53
def s55 : List ℕ := 63807 :: s54
def s56 : List ℕ := 63771 :: s55
def s57 : List ℕ := 63743 :: s56
def s58 : List ℕ := 63739 :: s57
def s59 : List ℕ := 63727 :: s58
def s60 : List ℕ := 63711 :: s59
def s61 : List ℕ := 63695 :: s60
def s62 : List ℕ := 63647 :: s61
def s63 : List ℕ := 63615 :: s62
def s64 : List ℕ := 63579 :: s63
def s65 : List ℕ := 63487 :: s64
def s66 : List ℕ := 63423 :: s65
def s67 : List ℕ := 63399 :: s66
def s68 : List ℕ := 63343 :: s67
def s69 : List ℕ := 63259 :: s68
def s70 : List ℕ := 63231 :: s69
def s71 : List ℕ := 63207 :: s70
def s72 : List ℕ := 63183 :: s71
def s73 : List ℕ := 63167 :: s72
def s74 : List ℕ := 63135 :: s73
def s75 : List ℕ := 63103 :: s74
def s76 : List ℕ := 63007 :: s75
def s77 : List ℕ := 63003 :: s76
def s78 : List ℕ := 62975 :: s77
def s79 : List ℕ := 62927 :: s78
def s80 : List ℕ := 62911 :: s79
def s81 : List ℕ := 62879 :: s80
def s82 : List ℕ := 62847 :: s81
def s83 : List ℕ := 62823 :: s82
def s84 : List ℕ := 62791 :: s83
def s85 : List ℕ := 62767 :: s84
def s86 : List ℕ := 62747 :: s85
def s87 : List ℕ := 62703 :: s86
def s88 : List ℕ := 62695 :: s87
def s89 : List ℕ := 62687 :: s88
def s90 : List ℕ := 62655 :: s89
def s91 : List ℕ := 62623 :: s90
def s92 : List ℕ := 62591 :: s91
def s93 : List ℕ := 62575 :: s92
def s94 : List ℕ := 62567 :: s93
def s95 : List ℕ := 62555 :: s94
def s96 : List ℕ := 62495 :: s95
def s97 : List ℕ := 62491 :: s96
def s98 : List ℕ := 62463 :: s97
def s99 : List ℕ := 62431 :: s98
def s100 : List ℕ := 62399 :: s99
def s101 : List ℕ := 62335 :: s100
def s102 : List ℕ := 62311 :: s101
def s103 : List ℕ := 62207 :: s102
def s104 : List ℕ := 62191 :: s103
def s105 : List ℕ := 62183 :: s104
def s106 : List ℕ := 62143 :: s105
def s107 : List ℕ := 62111 :: s106
def s108 : List ℕ := 62107 :: s107
def s109 : List ℕ := 62079 :: s108
def s110 : List ℕ := 62063 :: s109
def s111 : List ℕ := 62043 :: s110
def s112 : List ℕ := 61999 :: s111
def s113 : List ℕ := 61983 :: s112
def s114 : List ℕ := 61951 :: s113
def s115 : List ℕ := 61935 :: s114
def s116 : List ℕ := 61927 :: s115
def s117 : List ℕ := 61919 :: s116
def s118 : List ℕ := 61887 :: s117
def s119 : List ℕ := 61855 :: s118
def s120 : List ℕ := 61759 :: s119
def s121 : List ℕ := 61743 :: s120
def s122 : List ℕ := 61695 :: s121
def s123 : List ℕ := 61691 :: s122
def s124 : List ℕ := 61679 :: s123
def s125 : List ℕ := 61607 :: s124
def s126 : List ℕ := 61599 :: s125
def s127 : List ℕ := 61551 :: s126
def s128 : List ℕ := 61511 :: s127
def s129 : List ℕ := 61487 :: s128
def s130 : List ℕ := 61467 :: s129
def s131 : List ℕ := 61439 :: s130
def s132 : List ℕ := 61343 :: s131
def s133 : List ℕ := 61295 :: s132
def s134 : List ℕ := 61287 :: s133
def s135 : List ℕ := 61275 :: s134
def s136 : List ℕ := 61215 :: s135
def s137 : List ℕ := 61211 :: s136
def s138 : List ℕ := 61183 :: s137
def s139 : List ℕ := 61167 :: s138
def s140 : List ℕ := 61159 :: s139
def s141 : List ℕ := 61119 :: s140
def s142 : List ℕ := 61095 :: s141
def s143 : List ℕ := 61087 :: s142
def s144 : List ℕ := 61083 :: s143
def s145 : List ℕ := 61055 :: s144
def s146 : List ℕ := 61039 :: s145
def s147 : List ℕ := 60975 :: s146
def s148 : List ℕ := 60959 :: s147
def s149 : List ℕ := 60927 :: s148
def s150 : List ℕ := 60879 :: s149
def s151 : List ℕ := 60863 :: s150
def s152 : List ℕ := 60775 :: s151
def s153 : List ℕ := 60735 :: s152
def s154 : List ℕ := 60719 :: s153
def s155 : List ℕ := 60699 :: s154
def s156 : List ℕ := 60671 :: s155
def s157 : List ℕ := 60667 :: s156
def s158 : List ℕ := 60655 :: s157
def s159 : List ℕ := 60647 :: s158
def s160 : List ℕ := 60583 :: s159
def s161 : List ℕ := 60575 :: s160
def s162 : List ℕ := 60543 :: s161
def s163 : List ℕ := 60519 :: s162
def s164 : List ℕ := 60507 :: s163
def s165 : List ℕ := 60447 :: s164
def s166 : List ℕ := 60443 :: s165
def s167 : List ℕ := 60415 :: s166
def s168 : List ℕ := 60399 :: s167
def s169 : List ℕ := 60351 :: s168
def s170 : List ℕ := 60327 :: s169
def s171 : List ℕ := 60287 :: s170
def s172 : List ℕ := 60263 :: s171
def s173 : List ℕ := 60223 :: s172
def s174 : List ℕ := 60191 :: s173
def s175 : List ℕ := 60187 :: s174
def s176 : List ℕ := 60159 :: s175
def s177 : List ℕ := 60155 :: s176
def s178 : List ℕ := 60135 :: s177
def s179 : List ℕ := 60111 :: s178
def s180 : List ℕ := 60095 :: s179
def s181 : List ℕ := 60071 :: s180
def s182 : List ℕ := 60031 :: s181
def s183 : List ℕ := 59995 :: s182
def s184 : List ℕ := 59903 :: s183
def s185 : List ℕ := 59887 :: s184
def s186 : List ℕ := 59871 :: s185
def s187 : List ℕ := 59855 :: s186
def s188 : List ℕ := 59839 :: s187
def s189 : List ℕ := 59807 :: s188
def s190 : List ℕ := 59803 :: s189
def s191 : List ℕ := 59751 :: s190
def s192 : List ℕ := 59719 :: s191
def s193 : List ℕ := 59711 :: s192
def s194 : List ℕ := 59631 :: s193
def s195 : List ℕ := 59599 :: s194
def s196 : List ℕ := 59551 :: s195
def s197 : List ℕ := 59519 :: s196
def s198 : List ℕ := 59503 :: s197
def s199 : List ℕ := 59495 :: s198
def s200 : List ℕ := 59483 :: s199
def s201 : List ℕ := 59455 :: s200
def s202 : List ℕ := 59391 :: s201
def s203 : List ℕ := 59387 :: s202
def s204 : List ℕ := 59239 :: s203
def s205 : List ℕ := 59227 :: s204
def s206 : List ℕ := 59207 :: s205
def s207 : List ℕ := 59163 :: s206
def s208 : List ℕ := 59135 :: s207
def s209 : List ℕ := 59119 :: s208
def s210 : List ℕ := 59111 :: s209
def s211 : List ℕ := 59087 :: s210
def s212 : List ℕ := 59039 :: s211
def s213 : List ℕ := 59007 :: s212
def s214 : List ℕ := 58971 :: s213
def s215 : List ℕ := 58927 :: s214
def s216 : List ℕ := 58879 :: s215
def s217 : List ℕ := 58847 :: s216
def s218 : List ℕ := 58831 :: s217
def s219 : List ℕ := 58815 :: s218
def s220 : List ℕ := 58783 :: s219
def s221 : List ℕ := 58751 :: s220
def s222 : List ℕ := 58727 :: s221
def s223 : List ℕ := 58695 :: s222
def s224 : List ℕ := 58687 :: s223
def s225 : List ℕ := 58651 :: s224
def s226 : List ℕ := 58623 :: s225
def s227 : List ℕ := 58619 :: s226
def s228 : List ℕ := 58607 :: s227
def s229 : List ℕ := 58439 :: s228
def s230 : List ℕ := 58399 :: s229
def s231 : List ℕ := 58395 :: s230
def s232 : List ℕ := 58367 :: s231
def s233 : List ℕ := 58335 :: s232
def s234 : List ℕ := 58303 :: s233
def s235 : List ℕ := 58239 :: s234
def s236 : List ℕ := 58215 :: s235
def s237 : List ℕ := 58183 :: s236
def s238 : List ℕ := 58139 :: s237
def s239 : List ℕ := 58111 :: s238
def s240 : List ℕ := 58107 :: s239
def s241 : List ℕ := 58095 :: s240
def s242 : List ℕ := 58087 :: s241
def s243 : List ℕ := 58047 :: s242
def s244 : List ℕ := 58011 :: s243
def s245 : List ℕ := 57983 :: s244
def s246 : List ℕ := 57903 :: s245
def s247 : List ℕ := 57855 :: s246
def s248 : List ℕ := 57831 :: s247
def s249 : List ℕ := 57823 :: s248
def s250 : List ℕ := 57791 :: s249
def s251 : List ℕ := 57703 :: s250
def s252 : List ℕ := 57663 :: s251
def s253 : List ℕ := 57627 :: s252
def s254 : List ℕ := 57595 :: s253
def s255 : List ℕ := 57583 :: s254
def s256 : List ℕ := 57567 :: s255
def s257 : List ℕ := 57511 :: s256
def s258 : List ℕ := 57503 :: s257
def s259 : List ℕ := 57499 :: s258
def s260 : List ℕ := 57471 :: s259
def s261 : List ℕ := 57455 :: s260
def s262 : List ℕ := 57435 :: s261
def s263 : List ℕ := 57391 :: s262
def s264 : List ℕ := 57371 :: s263
def s265 : List ℕ := 57343 :: s264
def s266 : List ℕ := 57339 :: s265
def s267 : List ℕ := 57279 :: s266
def s268 : List ℕ := 57247 :: s267
def s269 : List ℕ := 57191 :: s268
def s270 : List ℕ := 57151 :: s269
def s271 : List ℕ := 57115 :: s270
def s272 : List ℕ := 57087 :: s271
def s273 : List ℕ := 57083 :: s272
def s274 : List ℕ := 57039 :: s273
def s275 : List ℕ := 57023 :: s274
def s276 : List ℕ := 56991 :: s275
def s277 : List ℕ := 56987 :: s276
def s278 : List ℕ := 56959 :: s277
def s279 : List ℕ := 56879 :: s278
def s280 : List ℕ := 56863 :: s279
def s281 : List ℕ := 56859 :: s280
def s282 : List ℕ := 56831 :: s281
def s283 : List ℕ := 56815 :: s282
def s284 : List ℕ := 56799 :: s283
def s285 : List ℕ := 56767 :: s284
def s286 : List ℕ := 56735 :: s285
def s287 : List ℕ := 56731 :: s286
def s288 : List ℕ := 56679 :: s287
def s289 : List ℕ := 56623 :: s288
def s290 : List ℕ := 56575 :: s289
def s291 : List ℕ := 56559 :: s290
def s292 : List ℕ := 56511 :: s291
def s293 : List ℕ := 56487 :: s292
def s294 : List ℕ := 56479 :: s293
def s295 : List ℕ := 56475 :: s294
def s296 : List ℕ := 56447 :: s295
def s297 : List ℕ := 56431 :: s296
def s298 : List ℕ := 56423 :: s297
def s299 : List ℕ := 56351 :: s298
def s300 : List ℕ := 56319 :: s299
def s301 : List ℕ := 56303 :: s300
def s302 : List ℕ := 56255 :: s301
def s303 : List ℕ := 56095 :: s302
def s304 : List ℕ := 56091 :: s303
def s305 : List ℕ := 56063 :: s304
def s306 : List ℕ := 56047 :: s305
def s307 : List ℕ := 56039 :: s306
def s308 : List ℕ := 56015 :: s307
def s309 : List ℕ := 55975 :: s308
def s310 : List ℕ := 55935 :: s309
def s311 : List ℕ := 55919 :: s310
def s312 : List ℕ := 55911 :: s311
def s313 : List ℕ := 55855 :: s312
def s314 : List ℕ := 55807 :: s313
def s315 : List ℕ := 55791 :: s314
def s316 : List ℕ := 55775 :: s315
def s317 : List ℕ := 55743 :: s316
def s318 : List ℕ := 55655 :: s317
def s319 : List ℕ := 55623 :: s318
def s320 : List ℕ := 55615 :: s319
def s321 : List ℕ := 55551 :: s320
def s322 : List ℕ := 55547 :: s321
def s323 : List ℕ := 55503 :: s322
def s324 : List ℕ := 55463 :: s323
def s325 : List ℕ := 55455 :: s324
def s326 : List ℕ := 55399 :: s325
def s327 : List ℕ := 55387 :: s326
def s328 : List ℕ := 55359 :: s327
def s329 : List ℕ := 55343 :: s328
def s330 : List ℕ := 55323 :: s329
def s331 : List ℕ := 55295 :: s330
def s332 : List ℕ := 55263 :: s331
def s333 : List ℕ := 55231 :: s332
def s334 : List ℕ := 55167 :: s333
def s335 : List ℕ := 55151 :: s334
def s336 : List ℕ := 55143 :: s335
def s337 : List ℕ := 55067 :: s336
def s338 : List ℕ := 55039 :: s337
def s339 : List ℕ := 55015 :: s338
def s340 : List ℕ := 54991 :: s339
def s341 : List ℕ := 54943 :: s340
def s342 : List ℕ := 54911 :: s341
def s343 : List ℕ := 54887 :: s342
def s344 : List ℕ := 54831 :: s343
def s345 : List ℕ := 54811 :: s344
def s346 : List ℕ := 54783 :: s345
def s347 : List ℕ := 54735 :: s346
def s348 : List ℕ := 54719 :: s347
def s349 : List ℕ := 54687 :: s348
def s350 : List ℕ := 54655 :: s349
def s351 : List ℕ := 54631 :: s350
def s352 : List ℕ := 54599 :: s351
def s353 : List ℕ := 54555 :: s352
def s354 : List ℕ := 54527 :: s353
def s355 : List ℕ := 54511 :: s354
def s356 : List ℕ := 54503 :: s355
def s357 : List ℕ := 54463 :: s356
def s358 : List ℕ := 54431 :: s357
def s359 : List ℕ := 54399 :: s358
def s360 : List ℕ := 54383 :: s359
def s361 : List ℕ := 54363 :: s360
def s362 : List ℕ := 54299 :: s361
def s363 : List ℕ := 54271 :: s362
def s364 : List ℕ := 54207 :: s363
def s365 : List ℕ := 54143 :: s364
def s366 : List ℕ := 54119 :: s365
def s367 : List ℕ := 54087 :: s366
def s368 : List ℕ := 54047 :: s367
def s369 : List ℕ := 54015 :: s368
def s370 : List ℕ := 53999 :: s369
def s371 : List ℕ := 53967 :: s370
def s372 : List ℕ := 53951 :: s371
def s373 : List ℕ := 53927 :: s372
def s374 : List ℕ := 53915 :: s373
def s375 : List ℕ := 53851 :: s374
def s376 : List ℕ := 53807 :: s375
def s377 : List ℕ := 53787 :: s376
def s378 : List ℕ := 53759 :: s377
def s379 : List ℕ := 53743 :: s378
def s380 : List ℕ := 53735 :: s379
def s381 : List ℕ := 53727 :: s380
def s382 : List ℕ := 53663 :: s381
def s383 : List ℕ := 53575 :: s382
def s384 : List ℕ := 53567 :: s383
def s385 : List ℕ := 53531 :: s384
def s386 : List ℕ := 53503 :: s385
def s387 : List ℕ := 53499 :: s386
def s388 : List ℕ := 53487 :: s387
def s389 : List ℕ := 53471 :: s388
def s390 : List ℕ := 53455 :: s389
def s391 : List ℕ := 53415 :: s390
def s392 : List ℕ := 53407 :: s391
def s393 : List ℕ := 53359 :: s392
def s394 : List ℕ := 53279 :: s393
def s395 : List ℕ := 53247 :: s394
def s396 : List ℕ := 53151 :: s395
def s397 : List ℕ := 53103 :: s396
def s398 : List ℕ := 53095 :: s397
def s399 : List ℕ := 53083 :: s398
def s400 : List ℕ := 53023 :: s399
def s401 : List ℕ := 53019 :: s400
def s402 : List ℕ := 52991 :: s401
def s403 : List ℕ := 52975 :: s402
def s404 : List ℕ := 52943 :: s403
def s405 : List ℕ := 52927 :: s404
def s406 : List ℕ := 52903 :: s405
def s407 : List ℕ := 52895 :: s406
def s408 : List ℕ := 52891 :: s407
def s409 : List ℕ := 52863 :: s408
def s410 : List ℕ := 52783 :: s409
def s411 : List ℕ := 52767 :: s410
def s412 : List ℕ := 52719 :: s411
def s413 : List ℕ := 52671 :: s412
def s414 : List ℕ := 52639 :: s413
def s415 : List ℕ := 52583 :: s414
def s416 : List ℕ := 52543 :: s415
def s417 : List ℕ := 52527 :: s416
def s418 : List ℕ := 52479 :: s417
def s419 : List ℕ := 52475 :: s418
def s420 : List ℕ := 52463 :: s419
def s421 : List ℕ := 52455 :: s420
def s422 : List ℕ := 52383 :: s421
def s423 : List ℕ := 52379 :: s422
def s424 : List ℕ := 52351 :: s423
def s425 : List ℕ := 52327 :: s424
def s426 : List ℕ := 52315 :: s425
def s427 : List ℕ := 52255 :: s426
def s428 : List ℕ := 52251 :: s427
def s429 : List ℕ := 52223 :: s428
def s430 : List ℕ := 52207 :: s429
def s431 : List ℕ := 52159 :: s430
def s432 : List ℕ := 52135 :: s431
def s433 : List ℕ := 52095 :: s432
def s434 : List ℕ := 52079 :: s433
def s435 : List ℕ := 52039 :: s434
def s436 : List ℕ := 51999 :: s435
def s437 : List ℕ := 51995 :: s436
def s438 : List ℕ := 51963 :: s437
def s439 : List ℕ := 51943 :: s438
def s440 : List ℕ := 51919 :: s439
def s441 : List ℕ := 51903 :: s440
def s442 : List ℕ := 51879 :: s441
def s443 : List ℕ := 51867 :: s442
def s444 : List ℕ := 51839 :: s443
def s445 : List ℕ := 51823 :: s444
def s446 : List ℕ := 51711 :: s445
def s447 : List ℕ := 51695 :: s446
def s448 : List ℕ := 51687 :: s447
def s449 : List ℕ := 51679 :: s448
def s450 : List ℕ := 51647 :: s449
def s451 : List ℕ := 51615 :: s450
def s452 : List ℕ := 51559 :: s451
def s453 : List ℕ := 51527 :: s452
def s454 : List ℕ := 51439 :: s453
def s455 : List ℕ := 51367 :: s454
def s456 : List ℕ := 51359 :: s455
def s457 : List ℕ := 51327 :: s456
def s458 : List ℕ := 51311 :: s457
def s459 : List ℕ := 51303 :: s458
def s460 : List ℕ := 51291 :: s459
def s461 : List ℕ := 51263 :: s460
def s462 : List ℕ := 51199 :: s461
def s463 : List ℕ := 51195 :: s462
def s464 : List ℕ := 51111 :: s463
def s465 : List ℕ := 51071 :: s464
def s466 : List ℕ := 51047 :: s465
def s467 : List ℕ := 51035 :: s466
def s468 : List ℕ := 51015 :: s467
def s469 : List ℕ := 50971 :: s468
def s470 : List ℕ := 50943 :: s469
def s471 : List ℕ := 50927 :: s470
def s472 : List ℕ := 50919 :: s471
def s473 : List ℕ := 50895 :: s472
def s474 : List ℕ := 50815 :: s473
def s475 : List ℕ := 50791 :: s474
def s476 : List ℕ := 50735 :: s475
def s477 : List ℕ := 50687 :: s476
def s478 : List ℕ := 50671 :: s477
def s479 : List ℕ := 50655 :: s478
def s480 : List ℕ := 50639 :: s479
def s481 : List ℕ := 50623 :: s480
def s482 : List ℕ := 50591 :: s481
def s483 : List ℕ := 50559 :: s482
def s484 : List ℕ := 50459 :: s483
def s485 : List ℕ := 50431 :: s484
def s486 : List ℕ := 50427 :: s485
def s487 : List ℕ := 50415 :: s486
def s488 : List ℕ := 50335 :: s487
def s489 : List ℕ := 50331 :: s488
def s490 : List ℕ := 50279 :: s489
def s491 : List ℕ := 50247 :: s490
def s492 : List ℕ := 50207 :: s491
def s493 : List ℕ := 50203 :: s492
def s494 : List ℕ := 50175 :: s493
def s495 : List ℕ := 50159 :: s494
def s496 : List ℕ := 50111 :: s495
def s497 : List ℕ := 50079 :: s496
def s498 : List ℕ := 50047 :: s497
def s499 : List ℕ := 50023 :: s498
def s500 : List ℕ := 50011 :: s499
def s501 : List ℕ := 49991 :: s500
def s502 : List ℕ := 49947 :: s501
def s503 : List ℕ := 49919 :: s502
def s504 : List ℕ := 49903 :: s503
def s505 : List ℕ := 49895 :: s504
def s506 : List ℕ := 49855 :: s505
def s507 : List ℕ := 49823 :: s506
def s508 : List ℕ := 49819 :: s507
def s509 : List ℕ := 49791 :: s508
def s510 : List ℕ := 49755 :: s509
def s511 : List ℕ := 49711 :: s510
def s512 : List ℕ := 49663 :: s511
def s513 : List ℕ := 49647 :: s512
def s514 : List ℕ := 49599 :: s513
def s515 : List ℕ := 49479 :: s514
def s516 : List ℕ := 49471 :: s515
def s517 : List ℕ := 49435 :: s516
def s518 : List ℕ := 49403 :: s517
def s519 : List ℕ := 49391 :: s518
def s520 : List ℕ := 49375 :: s519
def s521 : List ℕ := 49319 :: s520
def s522 : List ℕ := 49307 :: s521
def s523 : List ℕ := 49279 :: s522
def s524 : List ℕ := 49263 :: s523
def s525 : List ℕ := 49243 :: s524
def s526 : List ℕ := 49223 :: s525
def s527 : List ℕ := 49199 :: s526
def s528 : List ℕ := 49183 :: s527
def s529 : List ℕ := 49179 :: s528
def s530 : List ℕ := 49151 :: s529
def s531 : List ℕ := 49147 :: s530
def s532 : List ℕ := 49087 :: s531
def s533 : List ℕ := 49023 :: s532
def s534 : List ℕ := 48999 :: s533
def s535 : List ℕ := 48959 :: s534
def s536 : List ℕ := 48923 :: s535
def s537 : List ℕ := 48895 :: s536
def s538 : List ℕ := 48847 :: s537
def s539 : List ℕ := 48831 :: s538
def s540 : List ℕ := 48799 :: s539
def s541 : List ℕ := 48767 :: s540
def s542 : List ℕ := 48743 :: s541
def s543 : List ℕ := 48671 :: s542
def s544 : List ℕ := 48667 :: s543
def s545 : List ℕ := 48639 :: s544
def s546 : List ℕ := 48623 :: s545
def s547 : List ℕ := 48575 :: s546
def s548 : List ℕ := 48543 :: s547
def s549 : List ℕ := 48539 :: s548
def s550 : List ℕ := 48511 :: s549
def s551 : List ℕ := 48487 :: s550
def s552 : List ℕ := 48447 :: s551
def s553 : List ℕ := 48431 :: s552
def s554 : List ℕ := 48411 :: s553
def s555 : List ℕ := 48383 :: s554
def s556 : List ℕ := 48367 :: s555
def s557 : List ℕ := 48319 :: s556
def s558 : List ℕ := 48287 :: s557
def s559 : List ℕ := 48283 :: s558
def s560 : List ℕ := 48255 :: s559
def s561 : List ℕ := 48239 :: s560
def s562 : List ℕ := 48231 :: s561
def s563 : List ℕ := 48191 :: s562
def s564 : List ℕ := 48159 :: s563
def s565 : List ℕ := 48127 :: s564
def s566 : List ℕ := 48123 :: s565
def s567 : List ℕ := 47999 :: s566
def s568 : List ℕ := 47975 :: s567
def s569 : List ℕ := 47935 :: s568
def s570 : List ℕ := 47903 :: s569
def s571 : List ℕ := 47899 :: s570
def s572 : List ℕ := 47871 :: s571
def s573 : List ℕ := 47867 :: s572
def s574 : List ℕ := 47855 :: s573
def s575 : List ℕ := 47847 :: s574
def s576 : List ℕ := 47823 :: s575
def s577 : List ℕ := 47783 :: s576
def s578 : List ℕ := 47771 :: s577
def s579 : List ℕ := 47743 :: s578
def s580 : List ℕ := 47727 :: s579
def s581 : List ℕ := 47719 :: s580
def s582 : List ℕ := 47615 :: s581
def s583 : List ℕ := 47599 :: s582
def s584 : List ℕ := 47583 :: s583
def s585 : List ℕ := 47551 :: s584
def s586 : List ℕ := 47515 :: s585
def s587 : List ℕ := 47463 :: s586
def s588 : List ℕ := 47431 :: s587
def s589 : List ℕ := 47359 :: s588
def s590 : List ℕ := 47355 :: s589
def s591 : List ℕ := 47343 :: s590
def s592 : List ℕ := 47311 :: s591
def s593 : List ℕ := 47271 :: s592
def s594 : List ℕ := 47263 :: s593
def s595 : List ℕ := 47215 :: s594
def s596 : List ℕ := 47195 :: s595
def s597 : List ℕ := 47151 :: s596
def s598 : List ℕ := 47135 :: s597
def s599 : List ℕ := 47131 :: s598
def s600 : List ℕ := 47103 :: s599
def s601 : List ℕ := 47071 :: s600
def s602 : List ℕ := 47015 :: s601
def s603 : List ℕ := 46975 :: s602
def s604 : List ℕ := 46959 :: s603
def s605 : List ℕ := 46951 :: s604
def s606 : List ℕ := 46875 :: s605
def s607 : List ℕ := 46847 :: s606
def s608 : List ℕ := 46823 :: s607
def s609 : List ℕ := 46783 :: s608
def s610 : List ℕ := 46751 :: s609
def s611 : List ℕ := 46719 :: s610
def s612 : List ℕ := 46695 :: s611
def s613 : List ℕ := 46639 :: s612
def s614 : List ℕ := 46623 :: s613
def s615 : List ℕ := 46591 :: s614
def s616 : List ℕ := 46559 :: s615
def s617 : List ℕ := 46543 :: s616
def s618 : List ℕ := 46527 :: s617
def s619 : List ℕ := 46495 :: s618
def s620 : List ℕ := 46439 :: s619
def s621 : List ℕ := 46383 :: s620
def s622 : List ℕ := 46363 :: s621
def s623 : List ℕ := 46319 :: s622
def s624 : List ℕ := 46311 :: s623
def s625 : List ℕ := 46303 :: s624
def s626 : List ℕ := 46271 :: s625
def s627 : List ℕ := 46239 :: s626
def s628 : List ℕ := 46207 :: s627
def s629 : List ℕ := 46191 :: s628
def s630 : List ℕ := 46183 :: s629
def s631 : List ℕ := 46171 :: s630
def s632 : List ℕ := 46111 :: s631
def s633 : List ℕ := 46107 :: s632
def s634 : List ℕ := 46079 :: s633
def s635 : List ℕ := 46047 :: s634
def s636 : List ℕ := 46015 :: s635
def s637 : List ℕ := 45951 :: s636
def s638 : List ℕ := 45927 :: s637
def s639 : List ℕ := 45895 :: s638
def s640 : List ℕ := 45823 :: s639
def s641 : List ℕ := 45807 :: s640
def s642 : List ℕ := 45759 :: s641
def s643 : List ℕ := 45727 :: s642
def s644 : List ℕ := 45723 :: s643
def s645 : List ℕ := 45695 :: s644
def s646 : List ℕ := 45659 :: s645
def s647 : List ℕ := 45615 :: s646
def s648 : List ℕ := 45567 :: s647
def s649 : List ℕ := 45551 :: s648
def s650 : List ℕ := 45543 :: s649
def s651 : List ℕ := 45471 :: s650
def s652 : List ℕ := 45383 :: s651
def s653 : List ℕ := 45375 :: s652
def s654 : List ℕ := 45307 :: s653
def s655 : List ℕ := 45295 :: s654
def s656 : List ℕ := 45263 :: s655
def s657 : List ℕ := 45247 :: s656
def s658 : List ℕ := 45215 :: s657
def s659 : List ℕ := 45167 :: s658
def s660 : List ℕ := 45147 :: s659
def s661 : List ℕ := 45127 :: s660
def s662 : List ℕ := 45087 :: s661
def s663 : List ℕ := 45055 :: s662
def s664 : List ℕ := 44991 :: s663
def s665 : List ℕ := 44967 :: s664
def s666 : List ℕ := 44903 :: s665
def s667 : List ℕ := 44891 :: s666
def s668 : List ℕ := 44827 :: s667
def s669 : List ℕ := 44799 :: s668
def s670 : List ℕ := 44783 :: s669
def s671 : List ℕ := 44775 :: s670
def s672 : List ℕ := 44751 :: s671
def s673 : List ℕ := 44703 :: s672
def s674 : List ℕ := 44671 :: s673
def s675 : List ℕ := 44655 :: s674
def s676 : List ℕ := 44591 :: s675
def s677 : List ℕ := 44571 :: s676
def s678 : List ℕ := 44543 :: s677
def s679 : List ℕ := 44527 :: s678
def s680 : List ℕ := 44495 :: s679
def s681 : List ℕ := 44479 :: s680
def s682 : List ℕ := 44391 :: s681
def s683 : List ℕ := 44351 :: s682
def s684 : List ℕ := 44315 :: s683
def s685 : List ℕ := 44287 :: s684
def s686 : List ℕ := 44283 :: s685
def s687 : List ℕ := 44271 :: s686
def s688 : List ℕ := 44263 :: s687
def s689 : List ℕ := 44199 :: s688
def s690 : List ℕ := 44191 :: s689
def s691 : List ℕ := 44187 :: s690
def s692 : List ℕ := 44159 :: s691
def s693 : List ℕ := 44135 :: s692
def s694 : List ℕ := 44123 :: s693
def s695 : List ℕ := 44063 :: s694
def s696 : List ℕ := 44059 :: s695
def s697 : List ℕ := 44031 :: s696
def s698 : List ℕ := 44015 :: s697
def s699 : List ℕ := 43943 :: s698
def s700 : List ℕ := 43903 :: s699
def s701 : List ℕ := 43879 :: s700
def s702 : List ℕ := 43839 :: s701
def s703 : List ℕ := 43807 :: s702
def s704 : List ℕ := 43803 :: s703
def s705 : List ℕ := 43771 :: s704
def s706 : List ℕ := 43759 :: s705
def s707 : List ℕ := 43751 :: s706
def s708 : List ℕ := 43727 :: s707
def s709 : List ℕ := 43711 :: s708
def s710 : List ℕ := 43687 :: s709
def s711 : List ℕ := 43679 :: s710
def s712 : List ℕ := 43675 :: s711
def s713 : List ℕ := 43647 :: s712
def s714 : List ℕ := 43519 :: s713
def s715 : List ℕ := 43495 :: s714
def s716 : List ℕ := 43487 :: s715
def s717 : List ℕ := 43455 :: s716
def s718 : List ℕ := 43419 :: s717
def s719 : List ℕ := 43367 :: s718
def s720 : List ℕ := 43327 :: s719
def s721 : List ℕ := 43263 :: s720
def s722 : List ℕ := 43259 :: s721
def s723 : List ℕ := 43247 :: s722
def s724 : List ℕ := 43239 :: s723
def s725 : List ℕ := 43175 :: s724
def s726 : List ℕ := 43167 :: s725
def s727 : List ℕ := 43135 :: s726
def s728 : List ℕ := 43119 :: s727
def s729 : List ℕ := 43099 :: s728
def s730 : List ℕ := 43079 :: s729
def s731 : List ℕ := 43007 :: s730
def s732 : List ℕ := 43003 :: s731
def s733 : List ℕ := 42919 :: s732
def s734 : List ℕ := 42879 :: s733
def s735 : List ℕ := 42863 :: s734
def s736 : List ℕ := 42855 :: s735
def s737 : List ℕ := 42779 :: s736
def s738 : List ℕ := 42751 :: s737
def s739 : List ℕ := 42735 :: s738
def s740 : List ℕ := 42703 :: s739
def s741 : List ℕ := 42655 :: s740
def s742 : List ℕ := 42623 :: s741
def s743 : List ℕ := 42599 :: s742
def s744 : List ℕ := 42587 :: s743
def s745 : List ℕ := 42543 :: s744
def s746 : List ℕ := 42495 :: s745
def s747 : List ℕ := 42463 :: s746
def s748 : List ℕ := 42431 :: s747
def s749 : List ℕ := 42399 :: s748
def s750 : List ℕ := 42367 :: s749
def s751 : List ℕ := 42311 :: s750
def s752 : List ℕ := 42267 :: s751
def s753 : List ℕ := 42235 :: s752
def s754 : List ℕ := 42223 :: s753
def s755 : List ℕ := 42111 :: s754
def s756 : List ℕ := 42087 :: s755
def s757 : List ℕ := 42055 :: s756
def s758 : List ℕ := 42015 :: s757
def s759 : List ℕ := 42011 :: s758
def s760 : List ℕ := 41983 :: s759
def s761 : List ℕ := 41967 :: s760
def s762 : List ℕ := 41951 :: s761
def s763 : List ℕ := 41919 :: s762
def s764 : List ℕ := 41887 :: s763
def s765 : List ℕ := 41831 :: s764
def s766 : List ℕ := 41799 :: s765
def s767 : List ℕ := 41791 :: s766
def s768 : List ℕ := 41755 :: s767
def s769 : List ℕ := 41727 :: s768
def s770 : List ℕ := 41711 :: s769
def s771 : List ℕ := 41703 :: s770
def s772 : List ℕ := 41663 :: s771
def s773 : List ℕ := 41631 :: s772
def s774 : List ℕ := 41599 :: s773
def s775 : List ℕ := 41519 :: s774
def s776 : List ℕ := 41471 :: s775
def s777 : List ℕ := 41455 :: s776
def s778 : List ℕ := 41439 :: s777
def s779 : List ℕ := 41407 :: s778
def s780 : List ℕ := 41375 :: s779
def s781 : List ℕ := 41371 :: s780
def s782 : List ℕ := 41319 :: s781
def s783 : List ℕ := 41287 :: s782
def s784 : List ℕ := 41279 :: s783
def s785 : List ℕ := 41211 :: s784
def s786 : List ℕ := 41127 :: s785
def s787 : List ℕ := 41119 :: s786
def s788 : List ℕ := 41087 :: s787
def s789 : List ℕ := 41071 :: s788
def s790 : List ℕ := 41051 :: s789
def s791 : List ℕ := 41031 :: s790
def s792 : List ℕ := 41007 :: s791
def s793 : List ℕ := 40991 :: s792
def s794 : List ℕ := 40987 :: s793
def s795 : List ℕ := 40959 :: s794
def s796 : List ℕ := 40895 :: s795
def s797 : List ℕ := 40863 :: s796
def s798 : List ℕ := 40807 :: s797
def s799 : List ℕ := 40795 :: s798
def s800 : List ℕ := 40767 :: s799
def s801 : List ℕ := 40731 :: s800
def s802 : List ℕ := 40703 :: s801
def s803 : List ℕ := 40699 :: s802
def s804 : List ℕ := 40655 :: s803
def s805 : List ℕ := 40639 :: s804
def s806 : List ℕ := 40607 :: s805
def s807 : List ℕ := 40603 :: s806
def s808 : List ℕ := 40575 :: s807
def s809 : List ℕ := 40479 :: s808
def s810 : List ℕ := 40475 :: s809
def s811 : List ℕ := 40447 :: s810
def s812 : List ℕ := 40431 :: s811
def s813 : List ℕ := 40383 :: s812
def s814 : List ℕ := 40347 :: s813
def s815 : List ℕ := 40319 :: s814
def s816 : List ℕ := 40295 :: s815
def s817 : List ℕ := 40239 :: s816
def s818 : List ℕ := 40219 :: s817
def s819 : List ℕ := 40191 :: s818
def s820 : List ℕ := 40175 :: s819
def s821 : List ℕ := 40127 :: s820
def s822 : List ℕ := 40103 :: s821
def s823 : List ℕ := 40095 :: s822
def s824 : List ℕ := 40091 :: s823
def s825 : List ℕ := 40063 :: s824
def s826 : List ℕ := 40047 :: s825
def s827 : List ℕ := 39999 :: s826
def s828 : List ℕ := 39963 :: s827
def s829 : List ℕ := 39935 :: s828
def s830 : List ℕ := 39903 :: s829
def s831 : List ℕ := 39871 :: s830
def s832 : List ℕ := 39807 :: s831
def s833 : List ℕ := 39783 :: s832
def s834 : List ℕ := 39743 :: s833
def s835 : List ℕ := 39711 :: s834
def s836 : List ℕ := 39707 :: s835
def s837 : List ℕ := 39679 :: s836
def s838 : List ℕ := 39663 :: s837
def s839 : List ℕ := 39655 :: s838
def s840 : List ℕ := 39631 :: s839
def s841 : List ℕ := 39591 :: s840
def s842 : List ℕ := 39579 :: s841
def s843 : List ℕ := 39471 :: s842
def s844 : List ℕ := 39423 :: s843
def s845 : List ℕ := 39407 :: s844
def s846 : List ℕ := 39391 :: s845
def s847 : List ℕ := 39359 :: s846
def s848 : List ℕ := 39323 :: s847
def s849 : List ℕ := 39239 :: s848
def s850 : List ℕ := 39231 :: s849
def s851 : List ℕ := 39167 :: s850
def s852 : List ℕ := 39163 :: s851
def s853 : List ℕ := 39151 :: s852
def s854 : List ℕ := 39119 :: s853
def s855 : List ℕ := 39079 :: s854
def s856 : List ℕ := 39071 :: s855
def s857 : List ℕ := 39015 :: s856
def s858 : List ℕ := 39003 :: s857
def s859 : List ℕ := 38975 :: s858
def s860 : List ℕ := 38959 :: s859
def s861 : List ℕ := 38939 :: s860
def s862 : List ℕ := 38911 :: s861
def s863 : List ℕ := 38907 :: s862
def s864 : List ℕ := 38879 :: s863
def s865 : List ℕ := 38823 :: s864
def s866 : List ℕ := 38783 :: s865
def s867 : List ℕ := 38767 :: s866
def s868 : List ℕ := 38759 :: s867
def s869 : List ℕ := 38683 :: s868
def s870 : List ℕ := 38655 :: s869
def s871 : List ℕ := 38631 :: s870
def s872 : List ℕ := 38591 :: s871
def s873 : List ℕ := 38559 :: s872
def s874 : List ℕ := 38527 :: s873
def s875 : List ℕ := 38503 :: s874
def s876 : List ℕ := 38447 :: s875
def s877 : List ℕ := 38431 :: s876
def s878 : List ℕ := 38351 :: s877
def s879 : List ℕ := 38335 :: s878
def s880 : List ℕ := 38303 :: s879
def s881 : List ℕ := 38247 :: s880
def s882 : List ℕ := 38215 :: s881
def s883 : List ℕ := 38191 :: s882
def s884 : List ℕ := 38143 :: s883
def s885 : List ℕ := 38127 :: s884
def s886 : List ℕ := 38119 :: s885
def s887 : List ℕ := 38111 :: s886
def s888 : List ℕ := 38055 :: s887
def s889 : List ℕ := 38015 :: s888
def s890 : List ℕ := 37991 :: s889
def s891 : List ℕ := 37979 :: s890
def s892 : List ℕ := 37935 :: s891
def s893 : List ℕ := 37919 :: s892
def s894 : List ℕ := 37915 :: s893
def s895 : List ℕ := 37887 :: s894
def s896 : List ℕ := 37855 :: s895
def s897 : List ℕ := 37823 :: s896
def s898 : List ℕ := 37759 :: s897
def s899 : List ℕ := 37703 :: s898
def s900 : List ℕ := 37663 :: s899
def s901 : List ℕ := 37659 :: s900
def s902 : List ℕ := 37631 :: s901
def s903 : List ℕ := 37615 :: s902
def s904 : List ℕ := 37583 :: s903
def s905 : List ℕ := 37567 :: s904
def s906 : List ℕ := 37543 :: s905
def s907 : List ℕ := 37535 :: s906
def s908 : List ℕ := 37531 :: s907
def s909 : List ℕ := 37503 :: s908
def s910 : List ℕ := 37403 :: s909
def s911 : List ℕ := 37375 :: s910
def s912 : List ℕ := 37359 :: s911
def s913 : List ℕ := 37351 :: s912
def s914 : List ℕ := 37343 :: s913
def s915 : List ℕ := 37279 :: s914
def s916 : List ℕ := 37191 :: s915
def s917 : List ℕ := 37183 :: s916
def s918 : List ℕ := 37147 :: s917
def s919 : List ℕ := 37115 :: s918
def s920 : List ℕ := 37103 :: s919
def s921 : List ℕ := 37087 :: s920
def s922 : List ℕ := 37071 :: s921
def s923 : List ℕ := 37031 :: s922
def s924 : List ℕ := 37023 :: s923
def s925 : List ℕ := 36975 :: s924
def s926 : List ℕ := 36935 :: s925
def s927 : List ℕ := 36895 :: s926
def s928 : List ℕ := 36863 :: s927
def s929 : List ℕ := 36767 :: s928
def s930 : List ℕ := 36711 :: s929
def s931 : List ℕ := 36699 :: s930
def s932 : List ℕ := 36607 :: s931
def s933 : List ℕ := 36591 :: s932
def s934 : List ℕ := 36583 :: s933
def s935 : List ℕ := 36559 :: s934
def s936 : List ℕ := 36507 :: s935
def s937 : List ℕ := 36479 :: s936
def s938 : List ℕ := 36463 :: s937
def s939 : List ℕ := 36399 :: s938
def s940 : List ℕ := 36351 :: s939
def s941 : List ℕ := 36335 :: s940
def s942 : List ℕ := 36303 :: s941
def s943 : List ℕ := 36287 :: s942
def s944 : List ℕ := 36255 :: s943
def s945 : List ℕ := 36199 :: s944
def s946 : List ℕ := 36167 :: s945
def s947 : List ℕ := 36123 :: s946
def s948 : List ℕ := 36095 :: s947
def s949 : List ℕ := 36091 :: s948
def s950 : List ℕ := 36079 :: s949
def s951 : List ℕ := 36047 :: s950
def s952 : List ℕ := 36031 :: s951
def s953 : List ℕ := 36007 :: s952
def s954 : List ℕ := 35999 :: s953
def s955 : List ℕ := 35995 :: s954
def s956 : List ℕ := 35967 :: s955
def s957 : List ℕ := 35951 :: s956
def s958 : List ℕ := 35943 :: s957
def s959 : List ℕ := 35871 :: s958
def s960 : List ℕ := 35867 :: s959
def s961 : List ℕ := 35839 :: s960
def s962 : List ℕ := 35823 :: s961
def s963 : List ℕ := 35775 :: s962
def s964 : List ℕ := 35711 :: s963
def s965 : List ℕ := 35695 :: s964
def s966 : List ℕ := 35687 :: s965
def s967 : List ℕ := 35655 :: s966
def s968 : List ℕ := 35647 :: s967
def s969 : List ℕ := 35611 :: s968
def s970 : List ℕ := 35559 :: s969
def s971 : List ℕ := 35519 :: s970
def s972 : List ℕ := 35483 :: s971
def s973 : List ℕ := 35455 :: s972
def s974 : List ℕ := 35439 :: s973
def s975 : List ℕ := 35327 :: s974
def s976 : List ℕ := 35303 :: s975
def s977 : List ℕ := 35295 :: s976
def s978 : List ℕ := 35263 :: s977
def s979 : List ℕ := 35227 :: s978
def s980 : List ℕ := 35175 :: s979
def s981 : List ℕ := 35143 :: s980
def s982 : List ℕ := 35135 :: s981
def s983 : List ℕ := 35055 :: s982
def s984 : List ℕ := 34983 :: s983
def s985 : List ℕ := 34975 :: s984
def s986 : List ℕ := 34943 :: s985
def s987 : List ℕ := 34919 :: s986
def s988 : List ℕ := 34907 :: s987
def s989 : List ℕ := 34879 :: s988
def s990 : List ℕ := 34815 :: s989
def s991 : List ℕ := 34811 :: s990
def s992 : List ℕ := 34727 :: s991
def s993 : List ℕ := 34719 :: s992
def s994 : List ℕ := 34687 :: s993
def s995 : List ℕ := 34663 :: s994
def s996 : List ℕ := 34587 :: s995
def s997 : List ℕ := 34559 :: s996
def s998 : List ℕ := 34511 :: s997
def s999 : List ℕ := 34463 :: s998
def s1000 : List ℕ := 34459 :: s999
def s1001 : List ℕ := 34431 :: s1000
def s1002 : List ℕ := 34407 :: s1001
def s1003 : List ℕ := 34395 :: s1002
def s1004 : List ℕ := 34351 :: s1003
def s1005 : List ℕ := 34303 :: s1004
def s1006 : List ℕ := 34287 :: s1005
def s1007 : List ℕ := 34279 :: s1006
def s1008 : List ℕ := 34239 :: s1007
def s1009 : List ℕ := 34207 :: s1008
def s1010 : List ℕ := 34175 :: s1009
def s1011 : List ℕ := 34119 :: s1010
def s1012 : List ℕ := 34075 :: s1011
def s1013 : List ℕ := 34047 :: s1012
def s1014 : List ℕ := 34031 :: s1013
def s1015 : List ℕ := 34023 :: s1014
def s1016 : List ℕ := 33951 :: s1015
def s1017 : List ℕ := 33947 :: s1016
def s1018 : List ℕ := 33895 :: s1017
def s1019 : List ℕ := 33883 :: s1018
def s1020 : List ℕ := 33823 :: s1019
def s1021 : List ℕ := 33819 :: s1020
def s1022 : List ℕ := 33791 :: s1021
def s1023 : List ℕ := 33775 :: s1022
def s1024 : List ℕ := 33759 :: s1023
def s1025 : List ℕ := 33727 :: s1024
def s1026 : List ℕ := 33695 :: s1025
def s1027 : List ℕ := 33639 :: s1026
def s1028 : List ℕ := 33627 :: s1027
def s1029 : List ℕ := 33563 :: s1028
def s1030 : List ℕ := 33535 :: s1029
def s1031 : List ℕ := 33519 :: s1030
def s1032 : List ℕ := 33511 :: s1031
def s1033 : List ℕ := 33471 :: s1032
def s1034 : List ℕ := 33439 :: s1033
def s1035 : List ℕ := 33435 :: s1034
def s1036 : List ℕ := 33407 :: s1035
def s1037 : List ℕ := 33371 :: s1036
def s1038 : List ℕ := 33327 :: s1037
def s1039 : List ℕ := 33279 :: s1038
def s1040 : List ℕ := 33263 :: s1039
def s1041 : List ℕ := 33247 :: s1040
def s1042 : List ℕ := 33215 :: s1041
def s1043 : List ℕ := 33127 :: s1042
def s1044 : List ℕ := 33095 :: s1043
def s1045 : List ℕ := 33051 :: s1044
def s1046 : List ℕ := 33019 :: s1045
def s1047 : List ℕ := 32991 :: s1046
def s1048 : List ℕ := 32935 :: s1047
def s1049 : List ℕ := 32927 :: s1048
def s1050 : List ℕ := 32879 :: s1049
def s1051 : List ℕ := 32871 :: s1050
def s1052 : List ℕ := 32839 :: s1051
def s1053 : List ℕ := 32831 :: s1052
def s1054 : List ℕ := 32815 :: s1053
def s1055 : List ℕ := 32799 :: s1054
def s1056 : List ℕ := 32795 :: s1055
def s1057 : List ℕ := 32767 :: s1056
def s1058 : List ℕ := 32751 :: s1057
def s1059 : List ℕ := 32671 :: s1058
def s1060 : List ℕ := 32639 :: s1059
def s1061 : List ℕ := 32615 :: s1060
def s1062 : List ℕ := 32539 :: s1061
def s1063 : List ℕ := 32511 :: s1062
def s1064 : List ℕ := 32507 :: s1063
def s1065 : List ℕ := 32495 :: s1064
def s1066 : List ℕ := 32463 :: s1065
def s1067 : List ℕ := 32447 :: s1066
def s1068 : List ℕ := 32415 :: s1067
def s1069 : List ℕ := 32411 :: s1068
def s1070 : List ℕ := 32383 :: s1069
def s1071 : List ℕ := 32359 :: s1070
def s1072 : List ℕ := 32287 :: s1071
def s1073 : List ℕ := 32255 :: s1072
def s1074 : List ℕ := 32191 :: s1073
def s1075 : List ℕ := 32159 :: s1074
def s1076 : List ℕ := 32127 :: s1075
def s1077 : List ℕ := 32103 :: s1076
def s1078 : List ℕ := 32063 :: s1077
def s1079 : List ℕ := 32047 :: s1078
def s1080 : List ℕ := 32027 :: s1079
def s1081 : List ℕ := 31999 :: s1080
def s1082 : List ℕ := 31995 :: s1081
def s1083 : List ℕ := 31983 :: s1082
def s1084 : List ℕ := 31935 :: s1083
def s1085 : List ℕ := 31911 :: s1084
def s1086 : List ℕ := 31903 :: s1085
def s1087 : List ℕ := 31871 :: s1086
def s1088 : List ℕ := 31855 :: s1087
def s1089 : List ℕ := 31847 :: s1088
def s1090 : List ℕ := 31807 :: s1089
def s1091 : List ℕ := 31743 :: s1090
def s1092 : List ℕ := 31739 :: s1091
def s1093 : List ℕ := 31679 :: s1092
def s1094 : List ℕ := 31615 :: s1093
def s1095 : List ℕ := 31591 :: s1094
def s1096 : List ℕ := 31551 :: s1095
def s1097 : List ℕ := 31519 :: s1096
def s1098 : List ℕ := 31515 :: s1097
def s1099 : List ℕ := 31487 :: s1098
def s1100 : List ℕ := 31483 :: s1099
def s1101 : List ℕ := 31463 :: s1100
def s1102 : List ℕ := 31439 :: s1101
def s1103 : List ℕ := 31423 :: s1102
def s1104 : List ℕ := 31399 :: s1103
def s1105 : List ℕ := 31387 :: s1104
def s1106 : List ℕ := 31343 :: s1105
def s1107 : List ℕ := 31279 :: s1106
def s1108 : List ℕ := 31231 :: s1107
def s1109 : List ℕ := 31215 :: s1108
def s1110 : List ℕ := 31167 :: s1109
def s1111 : List ℕ := 31131 :: s1110
def s1112 : List ℕ := 31103 :: s1111
def s1113 : List ℕ := 31047 :: s1112
def s1114 : List ℕ := 31039 :: s1113
def s1115 : List ℕ := 31003 :: s1114
def s1116 : List ℕ := 30959 :: s1115
def s1117 : List ℕ := 30943 :: s1116
def s1118 : List ℕ := 30927 :: s1117
def s1119 : List ℕ := 30879 :: s1118
def s1120 : List ℕ := 30847 :: s1119
def s1121 : List ℕ := 30831 :: s1120
def s1122 : List ℕ := 30823 :: s1121
def s1123 : List ℕ := 30811 :: s1122
def s1124 : List ℕ := 30783 :: s1123
def s1125 : List ℕ := 30751 :: s1124
def s1126 : List ℕ := 30719 :: s1125
def s1127 : List ℕ := 30631 :: s1126
def s1128 : List ℕ := 30567 :: s1127
def s1129 : List ℕ := 30491 :: s1128
def s1130 : List ℕ := 30463 :: s1129
def s1131 : List ℕ := 30439 :: s1130
def s1132 : List ℕ := 30399 :: s1131
def s1133 : List ℕ := 30367 :: s1132
def s1134 : List ℕ := 30335 :: s1133
def s1135 : List ℕ := 30255 :: s1134
def s1136 : List ℕ := 30239 :: s1135
def s1137 : List ℕ := 30175 :: s1136
def s1138 : List ℕ := 30159 :: s1137
def s1139 : List ℕ := 30143 :: s1138
def s1140 : List ℕ := 30111 :: s1139
def s1141 : List ℕ := 30055 :: s1140
def s1142 : List ℕ := 30023 :: s1141
def s1143 : List ℕ := 29999 :: s1142
def s1144 : List ℕ := 29979 :: s1143
def s1145 : List ℕ := 29951 :: s1144
def s1146 : List ℕ := 29935 :: s1145
def s1147 : List ℕ := 29927 :: s1146
def s1148 : List ℕ := 29919 :: s1147
def s1149 : List ℕ := 29855 :: s1148
def s1150 : List ℕ := 29799 :: s1149
def s1151 : List ℕ := 29787 :: s1150
def s1152 : List ℕ := 29727 :: s1151
def s1153 : List ℕ := 29723 :: s1152
def s1154 : List ℕ := 29695 :: s1153
def s1155 : List ℕ := 29663 :: s1154
def s1156 : List ℕ := 29567 :: s1155
def s1157 : List ℕ := 29543 :: s1156
def s1158 : List ℕ := 29511 :: s1157
def s1159 : List ℕ := 29471 :: s1158
def s1160 : List ℕ := 29439 :: s1159
def s1161 : List ℕ := 29423 :: s1160
def s1162 : List ℕ := 29415 :: s1161
def s1163 : List ℕ := 29391 :: s1162
def s1164 : List ℕ := 29375 :: s1163
def s1165 : List ℕ := 29351 :: s1164
def s1166 : List ℕ := 29343 :: s1165
def s1167 : List ℕ := 29339 :: s1166
def s1168 : List ℕ := 29311 :: s1167
def s1169 : List ℕ := 29295 :: s1168
def s1170 : List ℕ := 29275 :: s1169
def s1171 : List ℕ := 29215 :: s1170
def s1172 : List ℕ := 29211 :: s1171
def s1173 : List ℕ := 29183 :: s1172
def s1174 : List ℕ := 29167 :: s1173
def s1175 : List ℕ := 29159 :: s1174
def s1176 : List ℕ := 29151 :: s1175
def s1177 : List ℕ := 29119 :: s1176
def s1178 : List ℕ := 28991 :: s1177
def s1179 : List ℕ := 28975 :: s1178
def s1180 : List ℕ := 28955 :: s1179
def s1181 : List ℕ := 28923 :: s1180
def s1182 : List ℕ := 28911 :: s1181
def s1183 : List ℕ := 28895 :: s1182
def s1184 : List ℕ := 28863 :: s1183
def s1185 : List ℕ := 28839 :: s1184
def s1186 : List ℕ := 28831 :: s1185
def s1187 : List ℕ := 28783 :: s1186
def s1188 : List ℕ := 28763 :: s1187
def s1189 : List ℕ := 28743 :: s1188
def s1190 : List ℕ := 28719 :: s1189
def s1191 : List ℕ := 28699 :: s1190
def s1192 : List ℕ := 28671 :: s1191
def s1193 : List ℕ := 28607 :: s1192
def s1194 : List ℕ := 28583 :: s1193
def s1195 : List ℕ := 28575 :: s1194
def s1196 : List ℕ := 28519 :: s1195
def s1197 : List ℕ := 28443 :: s1196
def s1198 : List ℕ := 28415 :: s1197
def s1199 : List ℕ := 28399 :: s1198
def s1200 : List ℕ := 28391 :: s1199
def s1201 : List ℕ := 28367 :: s1200
def s1202 : List ℕ := 28315 :: s1201
def s1203 : List ℕ := 28287 :: s1202
def s1204 : List ℕ := 28271 :: s1203
def s1205 : List ℕ := 28207 :: s1204
def s1206 : List ℕ := 28187 :: s1205
def s1207 : List ℕ := 28159 :: s1206
def s1208 : List ℕ := 28143 :: s1207
def s1209 : List ℕ := 28111 :: s1208
def s1210 : List ℕ := 28063 :: s1209
def s1211 : List ℕ := 28007 :: s1210
def s1212 : List ℕ := 27967 :: s1211
def s1213 : List ℕ := 27931 :: s1212
def s1214 : List ℕ := 27899 :: s1213
def s1215 : List ℕ := 27887 :: s1214
def s1216 : List ℕ := 27815 :: s1215
def s1217 : List ℕ := 27807 :: s1216
def s1218 : List ℕ := 27803 :: s1217
def s1219 : List ℕ := 27775 :: s1218
def s1220 : List ℕ := 27751 :: s1219
def s1221 : List ℕ := 27679 :: s1220
def s1222 : List ℕ := 27647 :: s1221
def s1223 : List ℕ := 27631 :: s1222
def s1224 : List ℕ := 27583 :: s1223
def s1225 : List ℕ := 27519 :: s1224
def s1226 : List ℕ := 27503 :: s1225
def s1227 : List ℕ := 27495 :: s1226
def s1228 : List ℕ := 27463 :: s1227
def s1229 : List ℕ := 27455 :: s1228
def s1230 : List ℕ := 27419 :: s1229
def s1231 : List ℕ := 27391 :: s1230
def s1232 : List ℕ := 27387 :: s1231
def s1233 : List ℕ := 27375 :: s1232
def s1234 : List ℕ := 27367 :: s1233
def s1235 : List ℕ := 27327 :: s1234
def s1236 : List ℕ := 27295 :: s1235
def s1237 : List ℕ := 27263 :: s1236
def s1238 : List ℕ := 27247 :: s1237
def s1239 : List ℕ := 27227 :: s1238
def s1240 : List ℕ := 27135 :: s1239
def s1241 : List ℕ := 27103 :: s1240
def s1242 : List ℕ := 27087 :: s1241
def s1243 : List ℕ := 27071 :: s1242
def s1244 : List ℕ := 27035 :: s1243
def s1245 : List ℕ := 26983 :: s1244
def s1246 : List ℕ := 26951 :: s1245
def s1247 : List ℕ := 26943 :: s1246
def s1248 : List ℕ := 26879 :: s1247
def s1249 : List ℕ := 26875 :: s1248
def s1250 : List ℕ := 26863 :: s1249
def s1251 : List ℕ := 26855 :: s1250
def s1252 : List ℕ := 26831 :: s1251
def s1253 : List ℕ := 26791 :: s1252
def s1254 : List ℕ := 26783 :: s1253
def s1255 : List ℕ := 26751 :: s1254
def s1256 : List ℕ := 26735 :: s1255
def s1257 : List ℕ := 26727 :: s1256
def s1258 : List ℕ := 26715 :: s1257
def s1259 : List ℕ := 26695 :: s1258
def s1260 : List ℕ := 26687 :: s1259
def s1261 : List ℕ := 26623 :: s1260
def s1262 : List ℕ := 26495 :: s1261
def s1263 : List ℕ := 26479 :: s1262
def s1264 : List ℕ := 26471 :: s1263
def s1265 : List ℕ := 26395 :: s1264
def s1266 : List ℕ := 26319 :: s1265
def s1267 : List ℕ := 26271 :: s1266
def s1268 : List ℕ := 26239 :: s1267
def s1269 : List ℕ := 26215 :: s1268
def s1270 : List ℕ := 26203 :: s1269
def s1271 : List ℕ := 26159 :: s1270
def s1272 : List ℕ := 26111 :: s1271
def s1273 : List ℕ := 26095 :: s1272
def s1274 : List ℕ := 26079 :: s1273
def s1275 : List ℕ := 26047 :: s1274
def s1276 : List ℕ := 25983 :: s1275
def s1277 : List ℕ := 25959 :: s1276
def s1278 : List ℕ := 25927 :: s1277
def s1279 : List ℕ := 25919 :: s1278
def s1280 : List ℕ := 25883 :: s1279
def s1281 : List ℕ := 25855 :: s1280
def s1282 : List ℕ := 25839 :: s1281
def s1283 : List ℕ := 25759 :: s1282
def s1284 : List ℕ := 25755 :: s1283
def s1285 : List ℕ := 25727 :: s1284
def s1286 : List ℕ := 25631 :: s1285
def s1287 : List ℕ := 25627 :: s1286
def s1288 : List ℕ := 25567 :: s1287
def s1289 : List ℕ := 25535 :: s1288
def s1290 : List ℕ := 25447 :: s1289
def s1291 : List ℕ := 25435 :: s1290
def s1292 : List ℕ := 25407 :: s1291
def s1293 : List ℕ := 25343 :: s1292
def s1294 : List ℕ := 25339 :: s1293
def s1295 : List ℕ := 25327 :: s1294
def s1296 : List ℕ := 25319 :: s1295
def s1297 : List ℕ := 25279 :: s1296
def s1298 : List ℕ := 25243 :: s1297
def s1299 : List ℕ := 25215 :: s1298
def s1300 : List ℕ := 25179 :: s1299
def s1301 : List ℕ := 25135 :: s1300
def s1302 : List ℕ := 25087 :: s1301
def s1303 : List ℕ := 25071 :: s1302
def s1304 : List ℕ := 25063 :: s1303
def s1305 : List ℕ := 25055 :: s1304
def s1306 : List ℕ := 25023 :: s1305
def s1307 : List ℕ := 24991 :: s1306
def s1308 : List ℕ := 24987 :: s1307
def s1309 : List ℕ := 24935 :: s1308
def s1310 : List ℕ := 24903 :: s1309
def s1311 : List ℕ := 24895 :: s1310
def s1312 : List ℕ := 24859 :: s1311
def s1313 : List ℕ := 24827 :: s1312
def s1314 : List ℕ := 24799 :: s1313
def s1315 : List ℕ := 24743 :: s1314
def s1316 : List ℕ := 24735 :: s1315
def s1317 : List ℕ := 24687 :: s1316
def s1318 : List ℕ := 24667 :: s1317
def s1319 : List ℕ := 24623 :: s1318
def s1320 : List ℕ := 24607 :: s1319
def s1321 : List ℕ := 24603 :: s1320
def s1322 : List ℕ := 24575 :: s1321
def s1323 : List ℕ := 24511 :: s1322
def s1324 : List ℕ := 24479 :: s1323
def s1325 : List ℕ := 24447 :: s1324
def s1326 : List ℕ := 24423 :: s1325
def s1327 : List ℕ := 24411 :: s1326
def s1328 : List ℕ := 24347 :: s1327
def s1329 : List ℕ := 24319 :: s1328
def s1330 : List ℕ := 24315 :: s1329
def s1331 : List ℕ := 24271 :: s1330
def s1332 : List ℕ := 24255 :: s1331
def s1333 : List ℕ := 24223 :: s1332
def s1334 : List ℕ := 24219 :: s1333
def s1335 : List ℕ := 24191 :: s1334
def s1336 : List ℕ := 24167 :: s1335
def s1337 : List ℕ := 24111 :: s1336
def s1338 : List ℕ := 24095 :: s1337
def s1339 : List ℕ := 24091 :: s1338
def s1340 : List ℕ := 24063 :: s1339
def s1341 : List ℕ := 24031 :: s1340
def s1342 : List ℕ := 23999 :: s1341
def s1343 : List ℕ := 23967 :: s1342
def s1344 : List ℕ := 23911 :: s1343
def s1345 : List ℕ := 23871 :: s1344
def s1346 : List ℕ := 23855 :: s1345
def s1347 : List ℕ := 23807 :: s1346
def s1348 : List ℕ := 23791 :: s1347
def s1349 : List ℕ := 23719 :: s1348
def s1350 : List ℕ := 23679 :: s1349
def s1351 : List ℕ := 23655 :: s1350
def s1352 : List ℕ := 23579 :: s1351
def s1353 : List ℕ := 23551 :: s1352
def s1354 : List ℕ := 23547 :: s1353
def s1355 : List ℕ := 23535 :: s1354
def s1356 : List ℕ := 23519 :: s1355
def s1357 : List ℕ := 23487 :: s1356
def s1358 : List ℕ := 23423 :: s1357
def s1359 : List ℕ := 23327 :: s1358
def s1360 : List ℕ := 23323 :: s1359
def s1361 : List ℕ := 23295 :: s1360
def s1362 : List ℕ := 23291 :: s1361
def s1363 : List ℕ := 23279 :: s1362
def s1364 : List ℕ := 23271 :: s1363
def s1365 : List ℕ := 23247 :: s1364
def s1366 : List ℕ := 23207 :: s1365
def s1367 : List ℕ := 23195 :: s1366
def s1368 : List ℕ := 23151 :: s1367
def s1369 : List ℕ := 23087 :: s1368
def s1370 : List ℕ := 23039 :: s1369
def s1371 : List ℕ := 23023 :: s1370
def s1372 : List ℕ := 23007 :: s1371
def s1373 : List ℕ := 22975 :: s1372
def s1374 : List ℕ := 22855 :: s1373
def s1375 : List ℕ := 22847 :: s1374
def s1376 : List ℕ := 22783 :: s1375
def s1377 : List ℕ := 22779 :: s1376
def s1378 : List ℕ := 22767 :: s1377
def s1379 : List ℕ := 22735 :: s1378
def s1380 : List ℕ := 22687 :: s1379
def s1381 : List ℕ := 22639 :: s1380
def s1382 : List ℕ := 22631 :: s1381
def s1383 : List ℕ := 22619 :: s1382
def s1384 : List ℕ := 22591 :: s1383
def s1385 : List ℕ := 22559 :: s1384
def s1386 : List ℕ := 22527 :: s1385
def s1387 : List ℕ := 22523 :: s1386
def s1388 : List ℕ := 22463 :: s1387
def s1389 : List ℕ := 22439 :: s1388
def s1390 : List ℕ := 22383 :: s1389
def s1391 : List ℕ := 22375 :: s1390
def s1392 : List ℕ := 22299 :: s1391
def s1393 : List ℕ := 22271 :: s1392
def s1394 : List ℕ := 22247 :: s1393
def s1395 : List ℕ := 22223 :: s1394
def s1396 : List ℕ := 22175 :: s1395
def s1397 : List ℕ := 22143 :: s1396
def s1398 : List ℕ := 22063 :: s1397
def s1399 : List ℕ := 22043 :: s1398
def s1400 : List ℕ := 21983 :: s1399
def s1401 : List ℕ := 21967 :: s1400
def s1402 : List ℕ := 21951 :: s1401
def s1403 : List ℕ := 21919 :: s1402
def s1404 : List ℕ := 21887 :: s1403
def s1405 : List ℕ := 21863 :: s1404
def s1406 : List ℕ := 21831 :: s1405
def s1407 : List ℕ := 21787 :: s1406
def s1408 : List ℕ := 21759 :: s1407
def s1409 : List ℕ := 21743 :: s1408
def s1410 : List ℕ := 21671 :: s1409
def s1411 : List ℕ := 21663 :: s1410
def s1412 : List ℕ := 21631 :: s1411
def s1413 : List ℕ := 21607 :: s1412
def s1414 : List ℕ := 21551 :: s1413
def s1415 : List ℕ := 21535 :: s1414
def s1416 : List ℕ := 21531 :: s1415
def s1417 : List ℕ := 21503 :: s1416
def s1418 : List ℕ := 21439 :: s1417
def s1419 : List ℕ := 21375 :: s1418
def s1420 : List ℕ := 21351 :: s1419
def s1421 : List ℕ := 21319 :: s1420
def s1422 : List ℕ := 21279 :: s1421
def s1423 : List ℕ := 21275 :: s1422
def s1424 : List ℕ := 21247 :: s1423
def s1425 : List ℕ := 21231 :: s1424
def s1426 : List ℕ := 21199 :: s1425
def s1427 : List ℕ := 21183 :: s1426
def s1428 : List ℕ := 21159 :: s1427
def s1429 : List ℕ := 21151 :: s1428
def s1430 : List ℕ := 21147 :: s1429
def s1431 : List ℕ := 21119 :: s1430
def s1432 : List ℕ := 21083 :: s1431
def s1433 : List ℕ := 21019 :: s1432
def s1434 : List ℕ := 20991 :: s1433
def s1435 : List ℕ := 20975 :: s1434
def s1436 : List ℕ := 20967 :: s1435
def s1437 : List ℕ := 20959 :: s1436
def s1438 : List ℕ := 20895 :: s1437
def s1439 : List ℕ := 20799 :: s1438
def s1440 : List ℕ := 20763 :: s1439
def s1441 : List ℕ := 20735 :: s1440
def s1442 : List ℕ := 20731 :: s1441
def s1443 : List ℕ := 20719 :: s1442
def s1444 : List ℕ := 20703 :: s1443
def s1445 : List ℕ := 20671 :: s1444
def s1446 : List ℕ := 20647 :: s1445
def s1447 : List ℕ := 20639 :: s1446
def s1448 : List ℕ := 20571 :: s1447
def s1449 : List ℕ := 20551 :: s1448
def s1450 : List ℕ := 20479 :: s1449
def s1451 : List ℕ := 20415 :: s1450
def s1452 : List ℕ := 20391 :: s1451
def s1453 : List ℕ := 20383 :: s1452
def s1454 : List ℕ := 20335 :: s1453
def s1455 : List ℕ := 20327 :: s1454
def s1456 : List ℕ := 20315 :: s1455
def s1457 : List ℕ := 20255 :: s1456
def s1458 : List ℕ := 20251 :: s1457
def s1459 : List ℕ := 20223 :: s1458
def s1460 : List ℕ := 20175 :: s1459
def s1461 : List ℕ := 20159 :: s1460
def s1462 : List ℕ := 20135 :: s1461
def s1463 : List ℕ := 20123 :: s1462
def s1464 : List ℕ := 20095 :: s1463
def s1465 : List ℕ := 20015 :: s1464
def s1466 : List ℕ := 19999 :: s1465
def s1467 : List ℕ := 19995 :: s1466
def s1468 : List ℕ := 19967 :: s1467
def s1469 : List ℕ := 19951 :: s1468
def s1470 : List ℕ := 19903 :: s1469
def s1471 : List ℕ := 19871 :: s1470
def s1472 : List ℕ := 19815 :: s1471
def s1473 : List ℕ := 19783 :: s1472
def s1474 : List ℕ := 19775 :: s1473
def s1475 : List ℕ := 19759 :: s1474
def s1476 : List ℕ := 19739 :: s1475
def s1477 : List ℕ := 19711 :: s1476
def s1478 : List ℕ := 19695 :: s1477
def s1479 : List ℕ := 19663 :: s1478
def s1480 : List ℕ := 19647 :: s1479
def s1481 : List ℕ := 19615 :: s1480
def s1482 : List ℕ := 19611 :: s1481
def s1483 : List ℕ := 19583 :: s1482
def s1484 : List ℕ := 19567 :: s1483
def s1485 : List ℕ := 19559 :: s1484
def s1486 : List ℕ := 19487 :: s1485
def s1487 : List ℕ := 19483 :: s1486
def s1488 : List ℕ := 19455 :: s1487
def s1489 : List ℕ := 19439 :: s1488
def s1490 : List ℕ := 19391 :: s1489
def s1491 : List ℕ := 19327 :: s1490
def s1492 : List ℕ := 19311 :: s1491
def s1493 : List ℕ := 19303 :: s1492
def s1494 : List ℕ := 19271 :: s1493
def s1495 : List ℕ := 19263 :: s1494
def s1496 : List ℕ := 19227 :: s1495
def s1497 : List ℕ := 19195 :: s1496
def s1498 : List ℕ := 19183 :: s1497
def s1499 : List ℕ := 19175 :: s1498
def s1500 : List ℕ := 19103 :: s1499
def s1501 : List ℕ := 19071 :: s1500
def s1502 : List ℕ := 19055 :: s1501
def s1503 : List ℕ := 18943 :: s1502
def s1504 : List ℕ := 18927 :: s1503
def s1505 : List ℕ := 18911 :: s1504
def s1506 : List ℕ := 18879 :: s1505
def s1507 : List ℕ := 18847 :: s1506
def s1508 : List ℕ := 18843 :: s1507
def s1509 : List ℕ := 18791 :: s1508
def s1510 : List ℕ := 18759 :: s1509
def s1511 : List ℕ := 18687 :: s1510
def s1512 : List ℕ := 18683 :: s1511
def s1513 : List ℕ := 18671 :: s1512
def s1514 : List ℕ := 18663 :: s1513
def s1515 : List ℕ := 18599 :: s1514
def s1516 : List ℕ := 18591 :: s1515
def s1517 : List ℕ := 18543 :: s1516
def s1518 : List ℕ := 18535 :: s1517
def s1519 : List ℕ := 18503 :: s1518
def s1520 : List ℕ := 18495 :: s1519
def s1521 : List ℕ := 18431 :: s1520
def s1522 : List ℕ := 18427 :: s1521
def s1523 : List ℕ := 18335 :: s1522
def s1524 : List ℕ := 18303 :: s1523
def s1525 : List ℕ := 18287 :: s1524
def s1526 : List ℕ := 18279 :: s1525
def s1527 : List ℕ := 18267 :: s1526
def s1528 : List ℕ := 18247 :: s1527
def s1529 : List ℕ := 18203 :: s1528
def s1530 : List ℕ := 18175 :: s1529
def s1531 : List ℕ := 18151 :: s1530
def s1532 : List ℕ := 18127 :: s1531
def s1533 : List ℕ := 18079 :: s1532
def s1534 : List ℕ := 18075 :: s1533
def s1535 : List ℕ := 18047 :: s1534
def s1536 : List ℕ := 18023 :: s1535
def s1537 : List ℕ := 17967 :: s1536
def s1538 : List ℕ := 17919 :: s1537
def s1539 : List ℕ := 17903 :: s1538
def s1540 : List ℕ := 17895 :: s1539
def s1541 : List ℕ := 17887 :: s1540
def s1542 : List ℕ := 17871 :: s1541
def s1543 : List ℕ := 17855 :: s1542
def s1544 : List ℕ := 17823 :: s1543
def s1545 : List ℕ := 17791 :: s1544
def s1546 : List ℕ := 17691 :: s1545
def s1547 : List ℕ := 17663 :: s1546
def s1548 : List ℕ := 17647 :: s1547
def s1549 : List ℕ := 17639 :: s1548
def s1550 : List ℕ := 17567 :: s1549
def s1551 : List ℕ := 17563 :: s1550
def s1552 : List ℕ := 17535 :: s1551
def s1553 : List ℕ := 17499 :: s1552
def s1554 : List ℕ := 17439 :: s1553
def s1555 : List ℕ := 17435 :: s1554
def s1556 : List ℕ := 17407 :: s1555
def s1557 : List ℕ := 17375 :: s1556
def s1558 : List ℕ := 17343 :: s1557
def s1559 : List ℕ := 17279 :: s1558
def s1560 : List ℕ := 17255 :: s1559
def s1561 : List ℕ := 17243 :: s1560
def s1562 : List ℕ := 17215 :: s1561
def s1563 : List ℕ := 17179 :: s1562
def s1564 : List ℕ := 17151 :: s1563
def s1565 : List ℕ := 17087 :: s1564
def s1566 : List ℕ := 17051 :: s1565
def s1567 : List ℕ := 17023 :: s1566
def s1568 : List ℕ := 16987 :: s1567
def s1569 : List ℕ := 16943 :: s1568
def s1570 : List ℕ := 16895 :: s1569
def s1571 : List ℕ := 16879 :: s1570
def s1572 : List ℕ := 16799 :: s1571
def s1573 : List ℕ := 16795 :: s1572
def s1574 : List ℕ := 16711 :: s1573
def s1575 : List ℕ := 16703 :: s1574
def s1576 : List ℕ := 16667 :: s1575
def s1577 : List ℕ := 16623 :: s1576
def s1578 : List ℕ := 16607 :: s1577
def s1579 : List ℕ := 16551 :: s1578
def s1580 : List ℕ := 16543 :: s1579
def s1581 : List ℕ := 16539 :: s1580
def s1582 : List ℕ := 16495 :: s1581
def s1583 : List ℕ := 16487 :: s1582
def s1584 : List ℕ := 16475 :: s1583
def s1585 : List ℕ := 16447 :: s1584
def s1586 : List ℕ := 16415 :: s1585
def s1587 : List ℕ := 16383 :: s1586
def s1588 : List ℕ := 16379 :: s1587
def s1589 : List ℕ := 16367 :: s1588
def s1590 : List ℕ := 16319 :: s1589
def s1591 : List ℕ := 16255 :: s1590
def s1592 : List ℕ := 16231 :: s1591
def s1593 : List ℕ := 16219 :: s1592
def s1594 : List ℕ := 16155 :: s1593
def s1595 : List ℕ := 16127 :: s1594
def s1596 : List ℕ := 16111 :: s1595
def s1597 : List ℕ := 16079 :: s1596
def s1598 : List ℕ := 16063 :: s1597
def s1599 : List ℕ := 16031 :: s1598
def s1600 : List ℕ := 15999 :: s1599
def s1601 : List ℕ := 15975 :: s1600
def s1602 : List ℕ := 15903 :: s1601
def s1603 : List ℕ := 15899 :: s1602
def s1604 : List ℕ := 15871 :: s1603
def s1605 : List ℕ := 15807 :: s1604
def s1606 : List ℕ := 15775 :: s1605
def s1607 : List ℕ := 15719 :: s1606
def s1608 : List ℕ := 15679 :: s1607
def s1609 : List ℕ := 15663 :: s1608
def s1610 : List ℕ := 15615 :: s1609
def s1611 : List ℕ := 15611 :: s1610
def s1612 : List ℕ := 15551 :: s1611
def s1613 : List ℕ := 15527 :: s1612
def s1614 : List ℕ := 15519 :: s1613
def s1615 : List ℕ := 15471 :: s1614
def s1616 : List ℕ := 15463 :: s1615
def s1617 : List ℕ := 15391 :: s1616
def s1618 : List ℕ := 15387 :: s1617
def s1619 : List ℕ := 15359 :: s1618
def s1620 : List ℕ := 15355 :: s1619
def s1621 : List ℕ := 15327 :: s1620
def s1622 : List ℕ := 15231 :: s1621
def s1623 : List ℕ := 15135 :: s1622
def s1624 : List ℕ := 15131 :: s1623
def s1625 : List ℕ := 15099 :: s1624
def s1626 : List ℕ := 15087 :: s1625
def s1627 : List ℕ := 15079 :: s1626
def s1628 : List ℕ := 15055 :: s1627
def s1629 : List ℕ := 15039 :: s1628
def s1630 : List ℕ := 15015 :: s1629
def s1631 : List ℕ := 15003 :: s1630
def s1632 : List ℕ := 14975 :: s1631
def s1633 : List ℕ := 14959 :: s1632
def s1634 : List ℕ := 14951 :: s1633
def s1635 : List ℕ := 14847 :: s1634
def s1636 : List ℕ := 14831 :: s1635
def s1637 : List ℕ := 14815 :: s1636
def s1638 : List ℕ := 14783 :: s1637
def s1639 : List ℕ := 14719 :: s1638
def s1640 : List ℕ := 14695 :: s1639
def s1641 : List ℕ := 14663 :: s1640
def s1642 : List ℕ := 14655 :: s1641
def s1643 : List ℕ := 14619 :: s1642
def s1644 : List ℕ := 14591 :: s1643
def s1645 : List ℕ := 14587 :: s1644
def s1646 : List ℕ := 14575 :: s1645
def s1647 : List ℕ := 14559 :: s1646
def s1648 : List ℕ := 14495 :: s1647
def s1649 : List ℕ := 14463 :: s1648
def s1650 : List ℕ := 14447 :: s1649
def s1651 : List ℕ := 14427 :: s1650
def s1652 : List ℕ := 14367 :: s1651
def s1653 : List ℕ := 14335 :: s1652
def s1654 : List ℕ := 14331 :: s1653
def s1655 : List ℕ := 14247 :: s1654
def s1656 : List ℕ := 14191 :: s1655
def s1657 : List ℕ := 14183 :: s1656
def s1658 : List ℕ := 14107 :: s1657
def s1659 : List ℕ := 14079 :: s1658
def s1660 : List ℕ := 14055 :: s1659
def s1661 : List ℕ := 13983 :: s1660
def s1662 : List ℕ := 13871 :: s1661
def s1663 : List ℕ := 13823 :: s1662
def s1664 : List ℕ := 13791 :: s1663
def s1665 : List ℕ := 13775 :: s1664
def s1666 : List ℕ := 13759 :: s1665
def s1667 : List ℕ := 13727 :: s1666
def s1668 : List ℕ := 13639 :: s1667
def s1669 : List ℕ := 13595 :: s1668
def s1670 : List ℕ := 13551 :: s1669
def s1671 : List ℕ := 13543 :: s1670
def s1672 : List ℕ := 13503 :: s1671
def s1673 : List ℕ := 13479 :: s1672
def s1674 : List ℕ := 13471 :: s1673
def s1675 : List ℕ := 13439 :: s1674
def s1676 : List ℕ := 13423 :: s1675
def s1677 : List ℕ := 13415 :: s1676
def s1678 : List ℕ := 13403 :: s1677
def s1679 : List ℕ := 13359 :: s1678
def s1680 : List ℕ := 13343 :: s1679
def s1681 : List ℕ := 13311 :: s1680
def s1682 : List ℕ := 13247 :: s1681
def s1683 : List ℕ := 13183 :: s1682
def s1684 : List ℕ := 13159 :: s1683
def s1685 : List ℕ := 13127 :: s1684
def s1686 : List ℕ := 13083 :: s1685
def s1687 : List ℕ := 13055 :: s1686
def s1688 : List ℕ := 13039 :: s1687
def s1689 : List ℕ := 13031 :: s1688
def s1690 : List ℕ := 12991 :: s1689
def s1691 : List ℕ := 12959 :: s1690
def s1692 : List ℕ := 12955 :: s1691
def s1693 : List ℕ := 12927 :: s1692
def s1694 : List ℕ := 12911 :: s1693
def s1695 : List ℕ := 12891 :: s1694
def s1696 : List ℕ := 12847 :: s1695
def s1697 : List ℕ := 12831 :: s1696
def s1698 : List ℕ := 12783 :: s1697
def s1699 : List ℕ := 12767 :: s1698
def s1700 : List ℕ := 12735 :: s1699
def s1701 : List ℕ := 12703 :: s1700
def s1702 : List ℕ := 12607 :: s1701
def s1703 : List ℕ := 12591 :: s1702
def s1704 : List ℕ := 12539 :: s1703
def s1705 : List ℕ := 12527 :: s1704
def s1706 : List ℕ := 12479 :: s1705
def s1707 : List ℕ := 12455 :: s1706
def s1708 : List ℕ := 12447 :: s1707
def s1709 : List ℕ := 12399 :: s1708
def s1710 : List ℕ := 12379 :: s1709
def s1711 : List ℕ := 12359 :: s1710
def s1712 : List ℕ := 12335 :: s1711
def s1713 : List ℕ := 12315 :: s1712
def s1714 : List ℕ := 12287 :: s1713
def s1715 : List ℕ := 12223 :: s1714
def s1716 : List ℕ := 12199 :: s1715
def s1717 : List ℕ := 12191 :: s1716
def s1718 : List ℕ := 12135 :: s1717
def s1719 : List ℕ := 12123 :: s1718
def s1720 : List ℕ := 12059 :: s1719
def s1721 : List ℕ := 12031 :: s1720
def s1722 : List ℕ := 12015 :: s1721
def s1723 : List ℕ := 11983 :: s1722
def s1724 : List ℕ := 11935 :: s1723
def s1725 : List ℕ := 11931 :: s1724
def s1726 : List ℕ := 11903 :: s1725
def s1727 : List ℕ := 11803 :: s1726
def s1728 : List ℕ := 11775 :: s1727
def s1729 : List ℕ := 11759 :: s1728
def s1730 : List ℕ := 11711 :: s1729
def s1731 : List ℕ := 11623 :: s1730
def s1732 : List ℕ := 11591 :: s1731
def s1733 : List ℕ := 11583 :: s1732
def s1734 : List ℕ := 11547 :: s1733
def s1735 : List ℕ := 11519 :: s1734
def s1736 : List ℕ := 11515 :: s1735
def s1737 : List ℕ := 11503 :: s1736
def s1738 : List ℕ := 11495 :: s1737
def s1739 : List ℕ := 11471 :: s1738
def s1740 : List ℕ := 11455 :: s1739
def s1741 : List ℕ := 11423 :: s1740
def s1742 : List ℕ := 11419 :: s1741
def s1743 : List ℕ := 11391 :: s1742
def s1744 : List ℕ := 11375 :: s1743
def s1745 : List ℕ := 11367 :: s1744
def s1746 : List ℕ := 11355 :: s1745
def s1747 : List ℕ := 11295 :: s1746
def s1748 : List ℕ := 11291 :: s1747
def s1749 : List ℕ := 11263 :: s1748
def s1750 : List ℕ := 11199 :: s1749
def s1751 : List ℕ := 11175 :: s1750
def s1752 : List ℕ := 11135 :: s1751
def s1753 : List ℕ := 11111 :: s1752
def s1754 : List ℕ := 11071 :: s1753
def s1755 : List ℕ := 11039 :: s1754
def s1756 : List ℕ := 11007 :: s1755
def s1757 : List ℕ := 11003 :: s1756
def s1758 : List ℕ := 10991 :: s1757
def s1759 : List ℕ := 10983 :: s1758
def s1760 : List ℕ := 10959 :: s1759
def s1761 : List ℕ := 10943 :: s1760
def s1762 : List ℕ := 10919 :: s1761
def s1763 : List ℕ := 10911 :: s1762
def s1764 : List ℕ := 10879 :: s1763
def s1765 : List ℕ := 10843 :: s1764
def s1766 : List ℕ := 10751 :: s1765
def s1767 : List ℕ := 10719 :: s1766
def s1768 : List ℕ := 10703 :: s1767
def s1769 : List ℕ := 10687 :: s1768
def s1770 : List ℕ := 10651 :: s1769
def s1771 : List ℕ := 10599 :: s1770
def s1772 : List ℕ := 10567 :: s1771
def s1773 : List ℕ := 10495 :: s1772
def s1774 : List ℕ := 10491 :: s1773
def s1775 : List ℕ := 10479 :: s1774
def s1776 : List ℕ := 10471 :: s1775
def s1777 : List ℕ := 10447 :: s1776
def s1778 : List ℕ := 10407 :: s1777
def s1779 : List ℕ := 10399 :: s1778
def s1780 : List ℕ := 10367 :: s1779
def s1781 : List ℕ := 10351 :: s1780
def s1782 : List ℕ := 10343 :: s1781
def s1783 : List ℕ := 10331 :: s1782
def s1784 : List ℕ := 10311 :: s1783
def s1785 : List ℕ := 10303 :: s1784
def s1786 : List ℕ := 10239 :: s1785
def s1787 : List ℕ := 10235 :: s1786
def s1788 : List ℕ := 10143 :: s1787
def s1789 : List ℕ := 10111 :: s1788
def s1790 : List ℕ := 10095 :: s1789
def s1791 : List ℕ := 10087 :: s1790
def s1792 : List ℕ := 10011 :: s1791
def s1793 : List ℕ := 9983 :: s1792
def s1794 : List ℕ := 9967 :: s1793
def s1795 : List ℕ := 9887 :: s1794
def s1796 : List ℕ := 9883 :: s1795
def s1797 : List ℕ := 9855 :: s1796
def s1798 : List ℕ := 9831 :: s1797
def s1799 : List ℕ := 9775 :: s1798
def s1800 : List ℕ := 9727 :: s1799
def s1801 : List ℕ := 9703 :: s1800
def s1802 : List ℕ := 9695 :: s1801
def s1803 : List ℕ := 9663 :: s1802
def s1804 : List ℕ := 9631 :: s1803
def s1805 : List ℕ := 9575 :: s1804
def s1806 : List ℕ := 9535 :: s1805
def s1807 : List ℕ := 9499 :: s1806
def s1808 : List ℕ := 9471 :: s1807
def s1809 : List ℕ := 9467 :: s1808
def s1810 : List ℕ := 9455 :: s1809
def s1811 : List ℕ := 9447 :: s1810
def s1812 : List ℕ := 9343 :: s1811
def s1813 : List ℕ := 9307 :: s1812
def s1814 : List ℕ := 9287 :: s1813
def s1815 : List ℕ := 9247 :: s1814
def s1816 : List ℕ := 9243 :: s1815
def s1817 : List ℕ := 9215 :: s1816
def s1818 : List ℕ := 9183 :: s1817
def s1819 : List ℕ := 9151 :: s1818
def s1820 : List ℕ := 9063 :: s1819
def s1821 : List ℕ := 9031 :: s1820
def s1822 : List ℕ := 9023 :: s1821
def s1823 : List ℕ := 8987 :: s1822
def s1824 : List ℕ := 8959 :: s1823
def s1825 : List ℕ := 8955 :: s1824
def s1826 : List ℕ := 8943 :: s1825
def s1827 : List ℕ := 8935 :: s1826
def s1828 : List ℕ := 8895 :: s1827
def s1829 : List ℕ := 8859 :: s1828
def s1830 : List ℕ := 8831 :: s1829
def s1831 : List ℕ := 8751 :: s1830
def s1832 : List ℕ := 8703 :: s1831
def s1833 : List ℕ := 8687 :: s1832
def s1834 : List ℕ := 8679 :: s1833
def s1835 : List ℕ := 8639 :: s1834
def s1836 : List ℕ := 8607 :: s1835
def s1837 : List ℕ := 8603 :: s1836
def s1838 : List ℕ := 8519 :: s1837
def s1839 : List ℕ := 8511 :: s1838
def s1840 : List ℕ := 8475 :: s1839
def s1841 : List ℕ := 8443 :: s1840
def s1842 : List ℕ := 8415 :: s1841
def s1843 : List ℕ := 8359 :: s1842
def s1844 : List ℕ := 8351 :: s1843
def s1845 : List ℕ := 8319 :: s1844
def s1846 : List ℕ := 8303 :: s1845
def s1847 : List ℕ := 8295 :: s1846
def s1848 : List ℕ := 8283 :: s1847
def s1849 : List ℕ := 8255 :: s1848
def s1850 : List ℕ := 8239 :: s1849
def s1851 : List ℕ := 8223 :: s1850
def s1852 : List ℕ := 8219 :: s1851
def s1853 : List ℕ := 8191 :: s1852
def s1854 : List ℕ := 8175 :: s1853
def s1855 : List ℕ := 8127 :: s1854
def s1856 : List ℕ := 8039 :: s1855
def s1857 : List ℕ := 8027 :: s1856
def s1858 : List ℕ := 7999 :: s1857
def s1859 : List ℕ := 7963 :: s1858
def s1860 : List ℕ := 7935 :: s1859
def s1861 : List ℕ := 7919 :: s1860
def s1862 : List ℕ := 7887 :: s1861
def s1863 : List ℕ := 7839 :: s1862
def s1864 : List ℕ := 7807 :: s1863
def s1865 : List ℕ := 7727 :: s1864
def s1866 : List ℕ := 7707 :: s1865
def s1867 : List ℕ := 7679 :: s1866
def s1868 : List ℕ := 7663 :: s1867
def s1869 : List ℕ := 7647 :: s1868
def s1870 : List ℕ := 7615 :: s1869
def s1871 : List ℕ := 7583 :: s1870
def s1872 : List ℕ := 7579 :: s1871
def s1873 : List ℕ := 7527 :: s1872
def s1874 : List ℕ := 7423 :: s1873
def s1875 : List ℕ := 7419 :: s1874
def s1876 : List ℕ := 7407 :: s1875
def s1877 : List ℕ := 7359 :: s1876
def s1878 : List ℕ := 7335 :: s1877
def s1879 : List ℕ := 7327 :: s1878
def s1880 : List ℕ := 7323 :: s1879
def s1881 : List ℕ := 7295 :: s1880
def s1882 : List ℕ := 7279 :: s1881
def s1883 : List ℕ := 7271 :: s1882
def s1884 : List ℕ := 7195 :: s1883
def s1885 : List ℕ := 7167 :: s1884
def s1886 : List ℕ := 7151 :: s1885
def s1887 : List ℕ := 7135 :: s1886
def s1888 : List ℕ := 7039 :: s1887
def s1889 : List ℕ := 6943 :: s1888
def s1890 : List ℕ := 6939 :: s1889
def s1891 : List ℕ := 6911 :: s1890
def s1892 : List ℕ := 6895 :: s1891
def s1893 : List ℕ := 6887 :: s1892
def s1894 : List ℕ := 6863 :: s1893
def s1895 : List ℕ := 6847 :: s1894
def s1896 : List ℕ := 6823 :: s1895
def s1897 : List ℕ := 6811 :: s1896
def s1898 : List ℕ := 6767 :: s1897
def s1899 : List ℕ := 6655 :: s1898
def s1900 : List ℕ := 6623 :: s1899
def s1901 : List ℕ := 6591 :: s1900
def s1902 : List ℕ := 6527 :: s1901
def s1903 : List ℕ := 6471 :: s1902
def s1904 : List ℕ := 6463 :: s1903
def s1905 : List ℕ := 6427 :: s1904
def s1906 : List ℕ := 6399 :: s1905
def s1907 : List ℕ := 6395 :: s1906
def s1908 : List ℕ := 6383 :: s1907
def s1909 : List ℕ := 6367 :: s1908
def s1910 : List ℕ := 6351 :: s1909
def s1911 : List ℕ := 6311 :: s1910
def s1912 : List ℕ := 6303 :: s1911
def s1913 : List ℕ := 6271 :: s1912
def s1914 : List ℕ := 6235 :: s1913
def s1915 : List ℕ := 6191 :: s1914
def s1916 : List ℕ := 6171 :: s1915
def s1917 : List ℕ := 6143 :: s1916
def s1918 : List ℕ := 6139 :: s1917
def s1919 : List ℕ := 6111 :: s1918
def s1920 : List ℕ := 6079 :: s1919
def s1921 : List ℕ := 6055 :: s1920
def s1922 : List ℕ := 6015 :: s1921
def s1923 : List ℕ := 5999 :: s1922
def s1924 : List ℕ := 5991 :: s1923
def s1925 : List ℕ := 5915 :: s1924
def s1926 : List ℕ := 5887 :: s1925
def s1927 : List ℕ := 5839 :: s1926
def s1928 : List ℕ := 5791 :: s1927
def s1929 : List ℕ := 5759 :: s1928
def s1930 : List ℕ := 5735 :: s1929
def s1931 : List ℕ := 5679 :: s1930
def s1932 : List ℕ := 5659 :: s1931
def s1933 : List ℕ := 5567 :: s1932
def s1934 : List ℕ := 5535 :: s1933
def s1935 : List ℕ := 5503 :: s1934
def s1936 : List ℕ := 5479 :: s1935
def s1937 : List ℕ := 5447 :: s1936
def s1938 : List ℕ := 5403 :: s1937
def s1939 : List ℕ := 5359 :: s1938
def s1940 : List ℕ := 5351 :: s1939
def s1941 : List ℕ := 5287 :: s1940
def s1942 : List ℕ := 5279 :: s1941
def s1943 : List ℕ := 5247 :: s1942
def s1944 : List ℕ := 5223 :: s1943
def s1945 : List ℕ := 5211 :: s1944
def s1946 : List ℕ := 5167 :: s1945
def s1947 : List ℕ := 5151 :: s1946
def s1948 : List ℕ := 5147 :: s1947
def s1949 : List ℕ := 5119 :: s1948
def s1950 : List ℕ := 5055 :: s1949
def s1951 : List ℕ := 4967 :: s1950
def s1952 : List ℕ := 4935 :: s1951
def s1953 : List ℕ := 4891 :: s1952
def s1954 : List ℕ := 4863 :: s1953
def s1955 : List ℕ := 4847 :: s1954
def s1956 : List ℕ := 4839 :: s1955
def s1957 : List ℕ := 4767 :: s1956
def s1958 : List ℕ := 4763 :: s1957
def s1959 : List ℕ := 4735 :: s1958
def s1960 : List ℕ := 4719 :: s1959
def s1961 : List ℕ := 4699 :: s1960
def s1962 : List ℕ := 4639 :: s1961
def s1963 : List ℕ := 4607 :: s1962
def s1964 : List ℕ := 4591 :: s1963
def s1965 : List ℕ := 4583 :: s1964
def s1966 : List ℕ := 4575 :: s1965
def s1967 : List ℕ := 4543 :: s1966
def s1968 : List ℕ := 4511 :: s1967
def s1969 : List ℕ := 4423 :: s1968
def s1970 : List ℕ := 4415 :: s1969
def s1971 : List ℕ := 4399 :: s1970
def s1972 : List ℕ := 4351 :: s1971
def s1973 : List ℕ := 4347 :: s1972
def s1974 : List ℕ := 4303 :: s1973
def s1975 : List ℕ := 4263 :: s1974
def s1976 : List ℕ := 4255 :: s1975
def s1977 : List ℕ := 4207 :: s1976
def s1978 : List ℕ := 4167 :: s1977
def s1979 : List ℕ := 4143 :: s1978
def s1980 : List ℕ := 4127 :: s1979
def s1981 : List ℕ := 4123 :: s1980
def s1982 : List ℕ := 4095 :: s1981
def s1983 : List ℕ := 3999 :: s1982
def s1984 : List ℕ := 3951 :: s1983
def s1985 : List ℕ := 3943 :: s1984
def s1986 : List ℕ := 3931 :: s1985
def s1987 : List ℕ := 3871 :: s1986
def s1988 : List ℕ := 3867 :: s1987
def s1989 : List ℕ := 3839 :: s1988
def s1990 : List ℕ := 3823 :: s1989
def s1991 : List ℕ := 3791 :: s1990
def s1992 : List ℕ := 3775 :: s1991
def s1993 : List ℕ := 3751 :: s1992
def s1994 : List ℕ := 3739 :: s1993
def s1995 : List ℕ := 3711 :: s1994
def s1996 : List ℕ := 3631 :: s1995
def s1997 : List ℕ := 3615 :: s1996
def s1998 : List ℕ := 3583 :: s1997
def s1999 : List ℕ := 3567 :: s1998
def s2000 : List ℕ := 3519 :: s1999
def s2001 : List ℕ := 3431 :: s2000
def s2002 : List ℕ := 3399 :: s2001
def s2003 : List ℕ := 3391 :: s2002
def s2004 : List ℕ := 3375 :: s2003
def s2005 : List ℕ := 3355 :: s2004
def s2006 : List ℕ := 3327 :: s2005
def s2007 : List ℕ := 3323 :: s2006
def s2008 : List ℕ := 3311 :: s2007
def s2009 : List ℕ := 3279 :: s2008
def s2010 : List ℕ := 3263 :: s2009
def s2011 : List ℕ := 3231 :: s2010
def s2012 : List ℕ := 3227 :: s2011
def s2013 : List ℕ := 3199 :: s2012
def s2014 : List ℕ := 3183 :: s2013
def s2015 : List ℕ := 3175 :: s2014
def s2016 : List ℕ := 3099 :: s2015
def s2017 : List ℕ := 3071 :: s2016
def s2018 : List ℕ := 3055 :: s2017
def s2019 : List ℕ := 3007 :: s2018
def s2020 : List ℕ := 2943 :: s2019
def s2021 : List ℕ := 2919 :: s2020
def s2022 : List ℕ := 2879 :: s2021
def s2023 : List ℕ := 2843 :: s2022
def s2024 : List ℕ := 2815 :: s2023
def s2025 : List ℕ := 2811 :: s2024
def s2026 : List ℕ := 2751 :: s2025
def s2027 : List ℕ := 2715 :: s2026
def s2028 : List ℕ := 2651 :: s2027
def s2029 : List ℕ := 2559 :: s2028
def s2030 : List ℕ := 2543 :: s2029
def s2031 : List ℕ := 2535 :: s2030
def s2032 : List ℕ := 2527 :: s2031
def s2033 : List ℕ := 2511 :: s2032
def s2034 : List ℕ := 2463 :: s2033
def s2035 : List ℕ := 2459 :: s2034
def s2036 : List ℕ := 2375 :: s2035
def s2037 : List ℕ := 2287 :: s2036
def s2038 : List ℕ := 2255 :: s2037
def s2039 : List ℕ := 2215 :: s2038
def s2040 : List ℕ := 2207 :: s2039
def s2041 : List ℕ := 2175 :: s2040
def s2042 : List ℕ := 2159 :: s2041
def s2043 : List ℕ := 2151 :: s2042
def s2044 : List ℕ := 2139 :: s2043
def s2045 : List ℕ := 2111 :: s2044
def s2046 : List ℕ := 2047 :: s2045
def s2047 : List ℕ := 2043 :: s2046
def s2048 : List ℕ := 1959 :: s2047
def s2049 : List ℕ := 1951 :: s2048
def s2050 : List ℕ := 1919 :: s2049
def s2051 : List ℕ := 1895 :: s2050
def s2052 : List ℕ := 1883 :: s2051
def s2053 : List ℕ := 1863 :: s2052
def s2054 : List ℕ := 1819 :: s2053
def s2055 : List ℕ := 1791 :: s2054
def s2056 : List ℕ := 1767 :: s2055
def s2057 : List ℕ := 1743 :: s2056
def s2058 : List ℕ := 1695 :: s2057
def s2059 : List ℕ := 1691 :: s2058
def s2060 : List ℕ := 1663 :: s2059
def s2061 : List ℕ := 1639 :: s2060
def s2062 : List ℕ := 1583 :: s2061
def s2063 : List ℕ := 1511 :: s2062
def s2064 : List ℕ := 1503 :: s2063
def s2065 : List ℕ := 1487 :: s2064
def s2066 : List ℕ := 1471 :: s2065
def s2067 : List ℕ := 1439 :: s2066
def s2068 : List ℕ := 1407 :: s2067
def s2069 : List ℕ := 1383 :: s2068
def s2070 : List ℕ := 1343 :: s2069
def s2071 : List ℕ := 1307 :: s2070
def s2072 : List ℕ := 1279 :: s2071
def s2073 : List ℕ := 1263 :: s2072
def s2074 : List ℕ := 1255 :: s2073
def s2075 : List ℕ := 1127 :: s2074
def s2076 : List ℕ := 1115 :: s2075
def s2077 : List ℕ := 1055 :: s2076
def s2078 : List ℕ := 1051 :: s2077
def s2079 : List ℕ := 1023 :: s2078
def s2080 : List ℕ := 1007 :: s2079
def s2081 : List ℕ := 991 :: s2080
def s2082 : List ℕ := 959 :: s2081
def s2083 : List ℕ := 927 :: s2082
def s2084 : List ℕ := 895 :: s2083
def s2085 : List ℕ := 871 :: s2084
def s2086 : List ℕ := 795 :: s2085
def s2087 : List ℕ := 763 :: s2086
def s2088 : List ℕ := 751 :: s2087
def s2089 : List ℕ := 743 :: s2088
def s2090 : List ℕ := 703 :: s2089
def s2091 : List ℕ := 671 :: s2090
def s2092 : List ℕ := 667 :: s2091
def s2093 : List ℕ := 639 :: s2092
def s2094 : List ℕ := 511 :: s2093
def s2095 : List ℕ := 495 :: s2094
def s2096 : List ℕ := 487 :: s2095
def s2097 : List ℕ := 447 :: s2096
def s2098 : List ℕ := 327 :: s2097
def s2099 : List ℕ := 319 :: s2098
def s2100 : List ℕ := 283 :: s2099
def s2101 : List ℕ := 251 :: s2100
def s2102 : List ℕ := 239 :: s2101
def s2103 : List ℕ := 223 :: s2102
def s2104 : List ℕ := 167 :: s2103
def s2105 : List ℕ := 159 :: s2104
def s2106 : List ℕ := 155 :: s2105
def s2107 : List ℕ := 111 :: s2106
def s2108 : List ℕ := 103 :: s2107
def s2109 : List ℕ := 91 :: s2108
def s2110 : List ℕ := 71 :: s2109
def s2111 : List ℕ := 63 :: s2110
def s2112 : List ℕ := 47 :: s2111
def s2113 : List ℕ := 31 :: s2112
def s2114 : List ℕ := 27 :: s2113

set_option maxRecDepth 100000 in
theorem blk7 : AllOK s264 := by
  have a0 : AllOK s0 := nil_ok
  have a1 : AllOK s1 := cons_ok 65535 s0 a0 (by decide +kernel)
  have a2 : AllOK s2 := cons_ok 65531 s1 a1 (by decide +kernel)
  have a3 : AllOK s3 := cons_ok 65519 s2 a2 (by decide +kernel)
  have a4 : AllOK s4 := cons_ok 65471 s3 a3 (by decide +kernel)
  have a5 : AllOK s5 := cons_ok 65383 s4 a4 (by decide +kernel)
  have a6 : AllOK s6 := cons_ok 65307 s5 a5 (by decide +kernel)
  have a7 : AllOK s7 := cons_ok 65279 s6 a6 (by decide +kernel)
  have a8 : AllOK s8 := cons_ok 65263 s7 a7 (by decide +kernel)
  have a9 : AllOK s9 := cons_ok 65231 s8 a8 (by decide +kernel)
  have a10 : AllOK s10 := cons_ok 65215 s9 a9 (by decide +kernel)
  have a11 : AllOK s11 := cons_ok 65151 s10 a10 (by decide +kernel)
  have a12 : AllOK s12 := cons_ok 65071 s11 a11 (by decide +kernel)
  have a13 : AllOK s13 := cons_ok 65055 s12 a12 (by decide +kernel)
  have a14 : AllOK s14 := cons_ok 65051 s13 a13 (by decide +kernel)
  have a15 : AllOK s15 := cons_ok 65023 s14 a14 (by decide +kernel)
  have a16 : AllOK s16 := cons_ok 64991 s15 a15 (by decide +kernel)
  have a17 : AllOK s17 := cons_ok 64959 s16 a16 (by decide +kernel)
  have a18 : AllOK s18 := cons_ok 64927 s17 a17 (by decide +kernel)
  have a19 : AllOK s19 := cons_ok 64895 s18 a18 (by decide +kernel)
  have a20 : AllOK s20 := cons_ok 64815 s19 a19 (by decide +kernel)
  have a21 : AllOK s21 := cons_ok 64795 s20 a20 (by decide +kernel)
  have a22 : AllOK s22 := cons_ok 64767 s21 a21 (by decide +kernel)
  have a23 : AllOK s23 := cons_ok 64763 s22 a22 (by decide +kernel)
  have a24 : AllOK s24 := cons_ok 64751 s23 a23 (by decide +kernel)
  have a25 : AllOK s25 := cons_ok 64703 s24 a24 (by decide +kernel)
  have a26 : AllOK s26 := cons_ok 64679 s25 a25 (by decide +kernel)
  have a27 : AllOK s27 := cons_ok 64671 s26 a26 (by decide +kernel)
  have a28 : AllOK s28 := cons_ok 64639 s27 a27 (by decide +kernel)
  have a29 : AllOK s29 := cons_ok 64623 s28 a28 (by decide +kernel)
  have a30 : AllOK s30 := cons_ok 64615 s29 a29 (by decide +kernel)
  have a31 : AllOK s31 := cons_ok 64575 s30 a30 (by decide +kernel)
  have a32 : AllOK s32 := cons_ok 64543 s31 a31 (by decide +kernel)
  have a33 : AllOK s33 := cons_ok 64511 s32 a32 (by decide +kernel)
  have a34 : AllOK s34 := cons_ok 64495 s33 a33 (by decide +kernel)
  have a35 : AllOK s35 := cons_ok 64383 s34 a34 (by decide +kernel)
  have a36 : AllOK s36 := cons_ok 64359 s35 a35 (by decide +kernel)
  have a37 : AllOK s37 := cons_ok 64319 s36 a36 (by decide +kernel)
  have a38 : AllOK s38 := cons_ok 64283 s37 a37 (by decide +kernel)
  have a39 : AllOK s39 := cons_ok 64255 s38 a38 (by decide +kernel)
  have a40 : AllOK s40 := cons_ok 64239 s39 a39 (by decide +kernel)
  have a41 : AllOK s41 := cons_ok 64231 s40 a40 (by decide +kernel)
  have a42 : AllOK s42 := cons_ok 64191 s41 a41 (by decide +kernel)
  have a43 : AllOK s43 := cons_ok 64155 s42 a42 (by decide +kernel)
  have a44 : AllOK s44 := cons_ok 64127 s43 a43 (by decide +kernel)
  have a45 : AllOK s45 := cons_ok 64111 s44 a44 (by decide +kernel)
  have a46 : AllOK s46 := cons_ok 64103 s45 a45 (by decide +kernel)
  have a47 : AllOK s47 := cons_ok 63999 s46 a46 (by decide +kernel)
  have a48 : AllOK s48 := cons_ok 63983 s47 a47 (by decide +kernel)
  have a49 : AllOK s49 := cons_ok 63967 s48 a48 (by decide +kernel)
  have a50 : AllOK s50 := cons_ok 63935 s49 a49 (by decide +kernel)
  have a51 : AllOK s51 := cons_ok 63899 s50 a50 (by decide +kernel)
  have a52 : AllOK s52 := cons_ok 63871 s51 a51 (by decide +kernel)
  have a53 : AllOK s53 := cons_ok 63847 s52 a52 (by decide +kernel)
  have a54 : AllOK s54 := cons_ok 63815 s53 a53 (by decide +kernel)
  have a55 : AllOK s55 := cons_ok 63807 s54 a54 (by decide +kernel)
  have a56 : AllOK s56 := cons_ok 63771 s55 a55 (by decide +kernel)
  have a57 : AllOK s57 := cons_ok 63743 s56 a56 (by decide +kernel)
  have a58 : AllOK s58 := cons_ok 63739 s57 a57 (by decide +kernel)
  have a59 : AllOK s59 := cons_ok 63727 s58 a58 (by decide +kernel)
  have a60 : AllOK s60 := cons_ok 63711 s59 a59 (by decide +kernel)
  have a61 : AllOK s61 := cons_ok 63695 s60 a60 (by decide +kernel)
  have a62 : AllOK s62 := cons_ok 63647 s61 a61 (by decide +kernel)
  have a63 : AllOK s63 := cons_ok 63615 s62 a62 (by decide +kernel)
  have a64 : AllOK s64 := cons_ok 63579 s63 a63 (by decide +kernel)
  have a65 : AllOK s65 := cons_ok 63487 s64 a64 (by decide +kernel)
  have a66 : AllOK s66 := cons_ok 63423 s65 a65 (by decide +kernel)
  have a67 : AllOK s67 := cons_ok 63399 s66 a66 (by decide +kernel)
  have a68 : AllOK s68 := cons_ok 63343 s67 a67 (by decide +kernel)
  have a69 : AllOK s69 := cons_ok 63259 s68 a68 (by decide +kernel)
  have a70 : AllOK s70 := cons_ok 63231 s69 a69 (by decide +kernel)
  have a71 : AllOK s71 := cons_ok 63207 s70 a70 (by decide +kernel)
  have a72 : AllOK s72 := cons_ok 63183 s71 a71 (by decide +kernel)
  have a73 : AllOK s73 := cons_ok 63167 s72 a72 (by decide +kernel)
  have a74 : AllOK s74 := cons_ok 63135 s73 a73 (by decide +kernel)
  have a75 : AllOK s75 := cons_ok 63103 s74 a74 (by decide +kernel)
  have a76 : AllOK s76 := cons_ok 63007 s75 a75 (by decide +kernel)
  have a77 : AllOK s77 := cons_ok 63003 s76 a76 (by decide +kernel)
  have a78 : AllOK s78 := cons_ok 62975 s77 a77 (by decide +kernel)
  have a79 : AllOK s79 := cons_ok 62927 s78 a78 (by decide +kernel)
  have a80 : AllOK s80 := cons_ok 62911 s79 a79 (by decide +kernel)
  have a81 : AllOK s81 := cons_ok 62879 s80 a80 (by decide +kernel)
  have a82 : AllOK s82 := cons_ok 62847 s81 a81 (by decide +kernel)
  have a83 : AllOK s83 := cons_ok 62823 s82 a82 (by decide +kernel)
  have a84 : AllOK s84 := cons_ok 62791 s83 a83 (by decide +kernel)
  have a85 : AllOK s85 := cons_ok 62767 s84 a84 (by decide +kernel)
  have a86 : AllOK s86 := cons_ok 62747 s85 a85 (by decide +kernel)
  have a87 : AllOK s87 := cons_ok 62703 s86 a86 (by decide +kernel)
  have a88 : AllOK s88 := cons_ok 62695 s87 a87 (by decide +kernel)
  have a89 : AllOK s89 := cons_ok 62687 s88 a88 (by decide +kernel)
  have a90 : AllOK s90 := cons_ok 62655 s89 a89 (by decide +kernel)
  have a91 : AllOK s91 := cons_ok 62623 s90 a90 (by decide +kernel)
  have a92 : AllOK s92 := cons_ok 62591 s91 a91 (by decide +kernel)
  have a93 : AllOK s93 := cons_ok 62575 s92 a92 (by decide +kernel)
  have a94 : AllOK s94 := cons_ok 62567 s93 a93 (by decide +kernel)
  have a95 : AllOK s95 := cons_ok 62555 s94 a94 (by decide +kernel)
  have a96 : AllOK s96 := cons_ok 62495 s95 a95 (by decide +kernel)
  have a97 : AllOK s97 := cons_ok 62491 s96 a96 (by decide +kernel)
  have a98 : AllOK s98 := cons_ok 62463 s97 a97 (by decide +kernel)
  have a99 : AllOK s99 := cons_ok 62431 s98 a98 (by decide +kernel)
  have a100 : AllOK s100 := cons_ok 62399 s99 a99 (by decide +kernel)
  have a101 : AllOK s101 := cons_ok 62335 s100 a100 (by decide +kernel)
  have a102 : AllOK s102 := cons_ok 62311 s101 a101 (by decide +kernel)
  have a103 : AllOK s103 := cons_ok 62207 s102 a102 (by decide +kernel)
  have a104 : AllOK s104 := cons_ok 62191 s103 a103 (by decide +kernel)
  have a105 : AllOK s105 := cons_ok 62183 s104 a104 (by decide +kernel)
  have a106 : AllOK s106 := cons_ok 62143 s105 a105 (by decide +kernel)
  have a107 : AllOK s107 := cons_ok 62111 s106 a106 (by decide +kernel)
  have a108 : AllOK s108 := cons_ok 62107 s107 a107 (by decide +kernel)
  have a109 : AllOK s109 := cons_ok 62079 s108 a108 (by decide +kernel)
  have a110 : AllOK s110 := cons_ok 62063 s109 a109 (by decide +kernel)
  have a111 : AllOK s111 := cons_ok 62043 s110 a110 (by decide +kernel)
  have a112 : AllOK s112 := cons_ok 61999 s111 a111 (by decide +kernel)
  have a113 : AllOK s113 := cons_ok 61983 s112 a112 (by decide +kernel)
  have a114 : AllOK s114 := cons_ok 61951 s113 a113 (by decide +kernel)
  have a115 : AllOK s115 := cons_ok 61935 s114 a114 (by decide +kernel)
  have a116 : AllOK s116 := cons_ok 61927 s115 a115 (by decide +kernel)
  have a117 : AllOK s117 := cons_ok 61919 s116 a116 (by decide +kernel)
  have a118 : AllOK s118 := cons_ok 61887 s117 a117 (by decide +kernel)
  have a119 : AllOK s119 := cons_ok 61855 s118 a118 (by decide +kernel)
  have a120 : AllOK s120 := cons_ok 61759 s119 a119 (by decide +kernel)
  have a121 : AllOK s121 := cons_ok 61743 s120 a120 (by decide +kernel)
  have a122 : AllOK s122 := cons_ok 61695 s121 a121 (by decide +kernel)
  have a123 : AllOK s123 := cons_ok 61691 s122 a122 (by decide +kernel)
  have a124 : AllOK s124 := cons_ok 61679 s123 a123 (by decide +kernel)
  have a125 : AllOK s125 := cons_ok 61607 s124 a124 (by decide +kernel)
  have a126 : AllOK s126 := cons_ok 61599 s125 a125 (by decide +kernel)
  have a127 : AllOK s127 := cons_ok 61551 s126 a126 (by decide +kernel)
  have a128 : AllOK s128 := cons_ok 61511 s127 a127 (by decide +kernel)
  have a129 : AllOK s129 := cons_ok 61487 s128 a128 (by decide +kernel)
  have a130 : AllOK s130 := cons_ok 61467 s129 a129 (by decide +kernel)
  have a131 : AllOK s131 := cons_ok 61439 s130 a130 (by decide +kernel)
  have a132 : AllOK s132 := cons_ok 61343 s131 a131 (by decide +kernel)
  have a133 : AllOK s133 := cons_ok 61295 s132 a132 (by decide +kernel)
  have a134 : AllOK s134 := cons_ok 61287 s133 a133 (by decide +kernel)
  have a135 : AllOK s135 := cons_ok 61275 s134 a134 (by decide +kernel)
  have a136 : AllOK s136 := cons_ok 61215 s135 a135 (by decide +kernel)
  have a137 : AllOK s137 := cons_ok 61211 s136 a136 (by decide +kernel)
  have a138 : AllOK s138 := cons_ok 61183 s137 a137 (by decide +kernel)
  have a139 : AllOK s139 := cons_ok 61167 s138 a138 (by decide +kernel)
  have a140 : AllOK s140 := cons_ok 61159 s139 a139 (by decide +kernel)
  have a141 : AllOK s141 := cons_ok 61119 s140 a140 (by decide +kernel)
  have a142 : AllOK s142 := cons_ok 61095 s141 a141 (by decide +kernel)
  have a143 : AllOK s143 := cons_ok 61087 s142 a142 (by decide +kernel)
  have a144 : AllOK s144 := cons_ok 61083 s143 a143 (by decide +kernel)
  have a145 : AllOK s145 := cons_ok 61055 s144 a144 (by decide +kernel)
  have a146 : AllOK s146 := cons_ok 61039 s145 a145 (by decide +kernel)
  have a147 : AllOK s147 := cons_ok 60975 s146 a146 (by decide +kernel)
  have a148 : AllOK s148 := cons_ok 60959 s147 a147 (by decide +kernel)
  have a149 : AllOK s149 := cons_ok 60927 s148 a148 (by decide +kernel)
  have a150 : AllOK s150 := cons_ok 60879 s149 a149 (by decide +kernel)
  have a151 : AllOK s151 := cons_ok 60863 s150 a150 (by decide +kernel)
  have a152 : AllOK s152 := cons_ok 60775 s151 a151 (by decide +kernel)
  have a153 : AllOK s153 := cons_ok 60735 s152 a152 (by decide +kernel)
  have a154 : AllOK s154 := cons_ok 60719 s153 a153 (by decide +kernel)
  have a155 : AllOK s155 := cons_ok 60699 s154 a154 (by decide +kernel)
  have a156 : AllOK s156 := cons_ok 60671 s155 a155 (by decide +kernel)
  have a157 : AllOK s157 := cons_ok 60667 s156 a156 (by decide +kernel)
  have a158 : AllOK s158 := cons_ok 60655 s157 a157 (by decide +kernel)
  have a159 : AllOK s159 := cons_ok 60647 s158 a158 (by decide +kernel)
  have a160 : AllOK s160 := cons_ok 60583 s159 a159 (by decide +kernel)
  have a161 : AllOK s161 := cons_ok 60575 s160 a160 (by decide +kernel)
  have a162 : AllOK s162 := cons_ok 60543 s161 a161 (by decide +kernel)
  have a163 : AllOK s163 := cons_ok 60519 s162 a162 (by decide +kernel)
  have a164 : AllOK s164 := cons_ok 60507 s163 a163 (by decide +kernel)
  have a165 : AllOK s165 := cons_ok 60447 s164 a164 (by decide +kernel)
  have a166 : AllOK s166 := cons_ok 60443 s165 a165 (by decide +kernel)
  have a167 : AllOK s167 := cons_ok 60415 s166 a166 (by decide +kernel)
  have a168 : AllOK s168 := cons_ok 60399 s167 a167 (by decide +kernel)
  have a169 : AllOK s169 := cons_ok 60351 s168 a168 (by decide +kernel)
  have a170 : AllOK s170 := cons_ok 60327 s169 a169 (by decide +kernel)
  have a171 : AllOK s171 := cons_ok 60287 s170 a170 (by decide +kernel)
  have a172 : AllOK s172 := cons_ok 60263 s171 a171 (by decide +kernel)
  have a173 : AllOK s173 := cons_ok 60223 s172 a172 (by decide +kernel)
  have a174 : AllOK s174 := cons_ok 60191 s173 a173 (by decide +kernel)
  have a175 : AllOK s175 := cons_ok 60187 s174 a174 (by decide +kernel)
  have a176 : AllOK s176 := cons_ok 60159 s175 a175 (by decide +kernel)
  have a177 : AllOK s177 := cons_ok 60155 s176 a176 (by decide +kernel)
  have a178 : AllOK s178 := cons_ok 60135 s177 a177 (by decide +kernel)
  have a179 : AllOK s179 := cons_ok 60111 s178 a178 (by decide +kernel)
  have a180 : AllOK s180 := cons_ok 60095 s179 a179 (by decide +kernel)
  have a181 : AllOK s181 := cons_ok 60071 s180 a180 (by decide +kernel)
  have a182 : AllOK s182 := cons_ok 60031 s181 a181 (by decide +kernel)
  have a183 : AllOK s183 := cons_ok 59995 s182 a182 (by decide +kernel)
  have a184 : AllOK s184 := cons_ok 59903 s183 a183 (by decide +kernel)
  have a185 : AllOK s185 := cons_ok 59887 s184 a184 (by decide +kernel)
  have a186 : AllOK s186 := cons_ok 59871 s185 a185 (by decide +kernel)
  have a187 : AllOK s187 := cons_ok 59855 s186 a186 (by decide +kernel)
  have a188 : AllOK s188 := cons_ok 59839 s187 a187 (by decide +kernel)
  have a189 : AllOK s189 := cons_ok 59807 s188 a188 (by decide +kernel)
  have a190 : AllOK s190 := cons_ok 59803 s189 a189 (by decide +kernel)
  have a191 : AllOK s191 := cons_ok 59751 s190 a190 (by decide +kernel)
  have a192 : AllOK s192 := cons_ok 59719 s191 a191 (by decide +kernel)
  have a193 : AllOK s193 := cons_ok 59711 s192 a192 (by decide +kernel)
  have a194 : AllOK s194 := cons_ok 59631 s193 a193 (by decide +kernel)
  have a195 : AllOK s195 := cons_ok 59599 s194 a194 (by decide +kernel)
  have a196 : AllOK s196 := cons_ok 59551 s195 a195 (by decide +kernel)
  have a197 : AllOK s197 := cons_ok 59519 s196 a196 (by decide +kernel)
  have a198 : AllOK s198 := cons_ok 59503 s197 a197 (by decide +kernel)
  have a199 : AllOK s199 := cons_ok 59495 s198 a198 (by decide +kernel)
  have a200 : AllOK s200 := cons_ok 59483 s199 a199 (by decide +kernel)
  have a201 : AllOK s201 := cons_ok 59455 s200 a200 (by decide +kernel)
  have a202 : AllOK s202 := cons_ok 59391 s201 a201 (by decide +kernel)
  have a203 : AllOK s203 := cons_ok 59387 s202 a202 (by decide +kernel)
  have a204 : AllOK s204 := cons_ok 59239 s203 a203 (by decide +kernel)
  have a205 : AllOK s205 := cons_ok 59227 s204 a204 (by decide +kernel)
  have a206 : AllOK s206 := cons_ok 59207 s205 a205 (by decide +kernel)
  have a207 : AllOK s207 := cons_ok 59163 s206 a206 (by decide +kernel)
  have a208 : AllOK s208 := cons_ok 59135 s207 a207 (by decide +kernel)
  have a209 : AllOK s209 := cons_ok 59119 s208 a208 (by decide +kernel)
  have a210 : AllOK s210 := cons_ok 59111 s209 a209 (by decide +kernel)
  have a211 : AllOK s211 := cons_ok 59087 s210 a210 (by decide +kernel)
  have a212 : AllOK s212 := cons_ok 59039 s211 a211 (by decide +kernel)
  have a213 : AllOK s213 := cons_ok 59007 s212 a212 (by decide +kernel)
  have a214 : AllOK s214 := cons_ok 58971 s213 a213 (by decide +kernel)
  have a215 : AllOK s215 := cons_ok 58927 s214 a214 (by decide +kernel)
  have a216 : AllOK s216 := cons_ok 58879 s215 a215 (by decide +kernel)
  have a217 : AllOK s217 := cons_ok 58847 s216 a216 (by decide +kernel)
  have a218 : AllOK s218 := cons_ok 58831 s217 a217 (by decide +kernel)
  have a219 : AllOK s219 := cons_ok 58815 s218 a218 (by decide +kernel)
  have a220 : AllOK s220 := cons_ok 58783 s219 a219 (by decide +kernel)
  have a221 : AllOK s221 := cons_ok 58751 s220 a220 (by decide +kernel)
  have a222 : AllOK s222 := cons_ok 58727 s221 a221 (by decide +kernel)
  have a223 : AllOK s223 := cons_ok 58695 s222 a222 (by decide +kernel)
  have a224 : AllOK s224 := cons_ok 58687 s223 a223 (by decide +kernel)
  have a225 : AllOK s225 := cons_ok 58651 s224 a224 (by decide +kernel)
  have a226 : AllOK s226 := cons_ok 58623 s225 a225 (by decide +kernel)
  have a227 : AllOK s227 := cons_ok 58619 s226 a226 (by decide +kernel)
  have a228 : AllOK s228 := cons_ok 58607 s227 a227 (by decide +kernel)
  have a229 : AllOK s229 := cons_ok 58439 s228 a228 (by decide +kernel)
  have a230 : AllOK s230 := cons_ok 58399 s229 a229 (by decide +kernel)
  have a231 : AllOK s231 := cons_ok 58395 s230 a230 (by decide +kernel)
  have a232 : AllOK s232 := cons_ok 58367 s231 a231 (by decide +kernel)
  have a233 : AllOK s233 := cons_ok 58335 s232 a232 (by decide +kernel)
  have a234 : AllOK s234 := cons_ok 58303 s233 a233 (by decide +kernel)
  have a235 : AllOK s235 := cons_ok 58239 s234 a234 (by decide +kernel)
  have a236 : AllOK s236 := cons_ok 58215 s235 a235 (by decide +kernel)
  have a237 : AllOK s237 := cons_ok 58183 s236 a236 (by decide +kernel)
  have a238 : AllOK s238 := cons_ok 58139 s237 a237 (by decide +kernel)
  have a239 : AllOK s239 := cons_ok 58111 s238 a238 (by decide +kernel)
  have a240 : AllOK s240 := cons_ok 58107 s239 a239 (by decide +kernel)
  have a241 : AllOK s241 := cons_ok 58095 s240 a240 (by decide +kernel)
  have a242 : AllOK s242 := cons_ok 58087 s241 a241 (by decide +kernel)
  have a243 : AllOK s243 := cons_ok 58047 s242 a242 (by decide +kernel)
  have a244 : AllOK s244 := cons_ok 58011 s243 a243 (by decide +kernel)
  have a245 : AllOK s245 := cons_ok 57983 s244 a244 (by decide +kernel)
  have a246 : AllOK s246 := cons_ok 57903 s245 a245 (by decide +kernel)
  have a247 : AllOK s247 := cons_ok 57855 s246 a246 (by decide +kernel)
  have a248 : AllOK s248 := cons_ok 57831 s247 a247 (by decide +kernel)
  have a249 : AllOK s249 := cons_ok 57823 s248 a248 (by decide +kernel)
  have a250 : AllOK s250 := cons_ok 57791 s249 a249 (by decide +kernel)
  have a251 : AllOK s251 := cons_ok 57703 s250 a250 (by decide +kernel)
  have a252 : AllOK s252 := cons_ok 57663 s251 a251 (by decide +kernel)
  have a253 : AllOK s253 := cons_ok 57627 s252 a252 (by decide +kernel)
  have a254 : AllOK s254 := cons_ok 57595 s253 a253 (by decide +kernel)
  have a255 : AllOK s255 := cons_ok 57583 s254 a254 (by decide +kernel)
  have a256 : AllOK s256 := cons_ok 57567 s255 a255 (by decide +kernel)
  have a257 : AllOK s257 := cons_ok 57511 s256 a256 (by decide +kernel)
  have a258 : AllOK s258 := cons_ok 57503 s257 a257 (by decide +kernel)
  have a259 : AllOK s259 := cons_ok 57499 s258 a258 (by decide +kernel)
  have a260 : AllOK s260 := cons_ok 57471 s259 a259 (by decide +kernel)
  have a261 : AllOK s261 := cons_ok 57455 s260 a260 (by decide +kernel)
  have a262 : AllOK s262 := cons_ok 57435 s261 a261 (by decide +kernel)
  have a263 : AllOK s263 := cons_ok 57391 s262 a262 (by decide +kernel)
  have a264 : AllOK s264 := cons_ok 57371 s263 a263 (by decide +kernel)
  exact a264

set_option maxRecDepth 100000 in
theorem blk6 : AllOK s529 := by
  have a264 : AllOK s264 := blk7
  have a265 : AllOK s265 := cons_ok 57343 s264 a264 (by decide +kernel)
  have a266 : AllOK s266 := cons_ok 57339 s265 a265 (by decide +kernel)
  have a267 : AllOK s267 := cons_ok 57279 s266 a266 (by decide +kernel)
  have a268 : AllOK s268 := cons_ok 57247 s267 a267 (by decide +kernel)
  have a269 : AllOK s269 := cons_ok 57191 s268 a268 (by decide +kernel)
  have a270 : AllOK s270 := cons_ok 57151 s269 a269 (by decide +kernel)
  have a271 : AllOK s271 := cons_ok 57115 s270 a270 (by decide +kernel)
  have a272 : AllOK s272 := cons_ok 57087 s271 a271 (by decide +kernel)
  have a273 : AllOK s273 := cons_ok 57083 s272 a272 (by decide +kernel)
  have a274 : AllOK s274 := cons_ok 57039 s273 a273 (by decide +kernel)
  have a275 : AllOK s275 := cons_ok 57023 s274 a274 (by decide +kernel)
  have a276 : AllOK s276 := cons_ok 56991 s275 a275 (by decide +kernel)
  have a277 : AllOK s277 := cons_ok 56987 s276 a276 (by decide +kernel)
  have a278 : AllOK s278 := cons_ok 56959 s277 a277 (by decide +kernel)
  have a279 : AllOK s279 := cons_ok 56879 s278 a278 (by decide +kernel)
  have a280 : AllOK s280 := cons_ok 56863 s279 a279 (by decide +kernel)
  have a281 : AllOK s281 := cons_ok 56859 s280 a280 (by decide +kernel)
  have a282 : AllOK s282 := cons_ok 56831 s281 a281 (by decide +kernel)
  have a283 : AllOK s283 := cons_ok 56815 s282 a282 (by decide +kernel)
  have a284 : AllOK s284 := cons_ok 56799 s283 a283 (by decide +kernel)
  have a285 : AllOK s285 := cons_ok 56767 s284 a284 (by decide +kernel)
  have a286 : AllOK s286 := cons_ok 56735 s285 a285 (by decide +kernel)
  have a287 : AllOK s287 := cons_ok 56731 s286 a286 (by decide +kernel)
  have a288 : AllOK s288 := cons_ok 56679 s287 a287 (by decide +kernel)
  have a289 : AllOK s289 := cons_ok 56623 s288 a288 (by decide +kernel)
  have a290 : AllOK s290 := cons_ok 56575 s289 a289 (by decide +kernel)
  have a291 : AllOK s291 := cons_ok 56559 s290 a290 (by decide +kernel)
  have a292 : AllOK s292 := cons_ok 56511 s291 a291 (by decide +kernel)
  have a293 : AllOK s293 := cons_ok 56487 s292 a292 (by decide +kernel)
  have a294 : AllOK s294 := cons_ok 56479 s293 a293 (by decide +kernel)
  have a295 : AllOK s295 := cons_ok 56475 s294 a294 (by decide +kernel)
  have a296 : AllOK s296 := cons_ok 56447 s295 a295 (by decide +kernel)
  have a297 : AllOK s297 := cons_ok 56431 s296 a296 (by decide +kernel)
  have a298 : AllOK s298 := cons_ok 56423 s297 a297 (by decide +kernel)
  have a299 : AllOK s299 := cons_ok 56351 s298 a298 (by decide +kernel)
  have a300 : AllOK s300 := cons_ok 56319 s299 a299 (by decide +kernel)
  have a301 : AllOK s301 := cons_ok 56303 s300 a300 (by decide +kernel)
  have a302 : AllOK s302 := cons_ok 56255 s301 a301 (by decide +kernel)
  have a303 : AllOK s303 := cons_ok 56095 s302 a302 (by decide +kernel)
  have a304 : AllOK s304 := cons_ok 56091 s303 a303 (by decide +kernel)
  have a305 : AllOK s305 := cons_ok 56063 s304 a304 (by decide +kernel)
  have a306 : AllOK s306 := cons_ok 56047 s305 a305 (by decide +kernel)
  have a307 : AllOK s307 := cons_ok 56039 s306 a306 (by decide +kernel)
  have a308 : AllOK s308 := cons_ok 56015 s307 a307 (by decide +kernel)
  have a309 : AllOK s309 := cons_ok 55975 s308 a308 (by decide +kernel)
  have a310 : AllOK s310 := cons_ok 55935 s309 a309 (by decide +kernel)
  have a311 : AllOK s311 := cons_ok 55919 s310 a310 (by decide +kernel)
  have a312 : AllOK s312 := cons_ok 55911 s311 a311 (by decide +kernel)
  have a313 : AllOK s313 := cons_ok 55855 s312 a312 (by decide +kernel)
  have a314 : AllOK s314 := cons_ok 55807 s313 a313 (by decide +kernel)
  have a315 : AllOK s315 := cons_ok 55791 s314 a314 (by decide +kernel)
  have a316 : AllOK s316 := cons_ok 55775 s315 a315 (by decide +kernel)
  have a317 : AllOK s317 := cons_ok 55743 s316 a316 (by decide +kernel)
  have a318 : AllOK s318 := cons_ok 55655 s317 a317 (by decide +kernel)
  have a319 : AllOK s319 := cons_ok 55623 s318 a318 (by decide +kernel)
  have a320 : AllOK s320 := cons_ok 55615 s319 a319 (by decide +kernel)
  have a321 : AllOK s321 := cons_ok 55551 s320 a320 (by decide +kernel)
  have a322 : AllOK s322 := cons_ok 55547 s321 a321 (by decide +kernel)
  have a323 : AllOK s323 := cons_ok 55503 s322 a322 (by decide +kernel)
  have a324 : AllOK s324 := cons_ok 55463 s323 a323 (by decide +kernel)
  have a325 : AllOK s325 := cons_ok 55455 s324 a324 (by decide +kernel)
  have a326 : AllOK s326 := cons_ok 55399 s325 a325 (by decide +kernel)
  have a327 : AllOK s327 := cons_ok 55387 s326 a326 (by decide +kernel)
  have a328 : AllOK s328 := cons_ok 55359 s327 a327 (by decide +kernel)
  have a329 : AllOK s329 := cons_ok 55343 s328 a328 (by decide +kernel)
  have a330 : AllOK s330 := cons_ok 55323 s329 a329 (by decide +kernel)
  have a331 : AllOK s331 := cons_ok 55295 s330 a330 (by decide +kernel)
  have a332 : AllOK s332 := cons_ok 55263 s331 a331 (by decide +kernel)
  have a333 : AllOK s333 := cons_ok 55231 s332 a332 (by decide +kernel)
  have a334 : AllOK s334 := cons_ok 55167 s333 a333 (by decide +kernel)
  have a335 : AllOK s335 := cons_ok 55151 s334 a334 (by decide +kernel)
  have a336 : AllOK s336 := cons_ok 55143 s335 a335 (by decide +kernel)
  have a337 : AllOK s337 := cons_ok 55067 s336 a336 (by decide +kernel)
  have a338 : AllOK s338 := cons_ok 55039 s337 a337 (by decide +kernel)
  have a339 : AllOK s339 := cons_ok 55015 s338 a338 (by decide +kernel)
  have a340 : AllOK s340 := cons_ok 54991 s339 a339 (by decide +kernel)
  have a341 : AllOK s341 := cons_ok 54943 s340 a340 (by decide +kernel)
  have a342 : AllOK s342 := cons_ok 54911 s341 a341 (by decide +kernel)
  have a343 : AllOK s343 := cons_ok 54887 s342 a342 (by decide +kernel)
  have a344 : AllOK s344 := cons_ok 54831 s343 a343 (by decide +kernel)
  have a345 : AllOK s345 := cons_ok 54811 s344 a344 (by decide +kernel)
  have a346 : AllOK s346 := cons_ok 54783 s345 a345 (by decide +kernel)
  have a347 : AllOK s347 := cons_ok 54735 s346 a346 (by decide +kernel)
  have a348 : AllOK s348 := cons_ok 54719 s347 a347 (by decide +kernel)
  have a349 : AllOK s349 := cons_ok 54687 s348 a348 (by decide +kernel)
  have a350 : AllOK s350 := cons_ok 54655 s349 a349 (by decide +kernel)
  have a351 : AllOK s351 := cons_ok 54631 s350 a350 (by decide +kernel)
  have a352 : AllOK s352 := cons_ok 54599 s351 a351 (by decide +kernel)
  have a353 : AllOK s353 := cons_ok 54555 s352 a352 (by decide +kernel)
  have a354 : AllOK s354 := cons_ok 54527 s353 a353 (by decide +kernel)
  have a355 : AllOK s355 := cons_ok 54511 s354 a354 (by decide +kernel)
  have a356 : AllOK s356 := cons_ok 54503 s355 a355 (by decide +kernel)
  have a357 : AllOK s357 := cons_ok 54463 s356 a356 (by decide +kernel)
  have a358 : AllOK s358 := cons_ok 54431 s357 a357 (by decide +kernel)
  have a359 : AllOK s359 := cons_ok 54399 s358 a358 (by decide +kernel)
  have a360 : AllOK s360 := cons_ok 54383 s359 a359 (by decide +kernel)
  have a361 : AllOK s361 := cons_ok 54363 s360 a360 (by decide +kernel)
  have a362 : AllOK s362 := cons_ok 54299 s361 a361 (by decide +kernel)
  have a363 : AllOK s363 := cons_ok 54271 s362 a362 (by decide +kernel)
  have a364 : AllOK s364 := cons_ok 54207 s363 a363 (by decide +kernel)
  have a365 : AllOK s365 := cons_ok 54143 s364 a364 (by decide +kernel)
  have a366 : AllOK s366 := cons_ok 54119 s365 a365 (by decide +kernel)
  have a367 : AllOK s367 := cons_ok 54087 s366 a366 (by decide +kernel)
  have a368 : AllOK s368 := cons_ok 54047 s367 a367 (by decide +kernel)
  have a369 : AllOK s369 := cons_ok 54015 s368 a368 (by decide +kernel)
  have a370 : AllOK s370 := cons_ok 53999 s369 a369 (by decide +kernel)
  have a371 : AllOK s371 := cons_ok 53967 s370 a370 (by decide +kernel)
  have a372 : AllOK s372 := cons_ok 53951 s371 a371 (by decide +kernel)
  have a373 : AllOK s373 := cons_ok 53927 s372 a372 (by decide +kernel)
  have a374 : AllOK s374 := cons_ok 53915 s373 a373 (by decide +kernel)
  have a375 : AllOK s375 := cons_ok 53851 s374 a374 (by decide +kernel)
  have a376 : AllOK s376 := cons_ok 53807 s375 a375 (by decide +kernel)
  have a377 : AllOK s377 := cons_ok 53787 s376 a376 (by decide +kernel)
  have a378 : AllOK s378 := cons_ok 53759 s377 a377 (by decide +kernel)
  have a379 : AllOK s379 := cons_ok 53743 s378 a378 (by decide +kernel)
  have a380 : AllOK s380 := cons_ok 53735 s379 a379 (by decide +kernel)
  have a381 : AllOK s381 := cons_ok 53727 s380 a380 (by decide +kernel)
  have a382 : AllOK s382 := cons_ok 53663 s381 a381 (by decide +kernel)
  have a383 : AllOK s383 := cons_ok 53575 s382 a382 (by decide +kernel)
  have a384 : AllOK s384 := cons_ok 53567 s383 a383 (by decide +kernel)
  have a385 : AllOK s385 := cons_ok 53531 s384 a384 (by decide +kernel)
  have a386 : AllOK s386 := cons_ok 53503 s385 a385 (by decide +kernel)
  have a387 : AllOK s387 := cons_ok 53499 s386 a386 (by decide +kernel)
  have a388 : AllOK s388 := cons_ok 53487 s387 a387 (by decide +kernel)
  have a389 : AllOK s389 := cons_ok 53471 s388 a388 (by decide +kernel)
  have a390 : AllOK s390 := cons_ok 53455 s389 a389 (by decide +kernel)
  have a391 : AllOK s391 := cons_ok 53415 s390 a390 (by decide +kernel)
  have a392 : AllOK s392 := cons_ok 53407 s391 a391 (by decide +kernel)
  have a393 : AllOK s393 := cons_ok 53359 s392 a392 (by decide +kernel)
  have a394 : AllOK s394 := cons_ok 53279 s393 a393 (by decide +kernel)
  have a395 : AllOK s395 := cons_ok 53247 s394 a394 (by decide +kernel)
  have a396 : AllOK s396 := cons_ok 53151 s395 a395 (by decide +kernel)
  have a397 : AllOK s397 := cons_ok 53103 s396 a396 (by decide +kernel)
  have a398 : AllOK s398 := cons_ok 53095 s397 a397 (by decide +kernel)
  have a399 : AllOK s399 := cons_ok 53083 s398 a398 (by decide +kernel)
  have a400 : AllOK s400 := cons_ok 53023 s399 a399 (by decide +kernel)
  have a401 : AllOK s401 := cons_ok 53019 s400 a400 (by decide +kernel)
  have a402 : AllOK s402 := cons_ok 52991 s401 a401 (by decide +kernel)
  have a403 : AllOK s403 := cons_ok 52975 s402 a402 (by decide +kernel)
  have a404 : AllOK s404 := cons_ok 52943 s403 a403 (by decide +kernel)
  have a405 : AllOK s405 := cons_ok 52927 s404 a404 (by decide +kernel)
  have a406 : AllOK s406 := cons_ok 52903 s405 a405 (by decide +kernel)
  have a407 : AllOK s407 := cons_ok 52895 s406 a406 (by decide +kernel)
  have a408 : AllOK s408 := cons_ok 52891 s407 a407 (by decide +kernel)
  have a409 : AllOK s409 := cons_ok 52863 s408 a408 (by decide +kernel)
  have a410 : AllOK s410 := cons_ok 52783 s409 a409 (by decide +kernel)
  have a411 : AllOK s411 := cons_ok 52767 s410 a410 (by decide +kernel)
  have a412 : AllOK s412 := cons_ok 52719 s411 a411 (by decide +kernel)
  have a413 : AllOK s413 := cons_ok 52671 s412 a412 (by decide +kernel)
  have a414 : AllOK s414 := cons_ok 52639 s413 a413 (by decide +kernel)
  have a415 : AllOK s415 := cons_ok 52583 s414 a414 (by decide +kernel)
  have a416 : AllOK s416 := cons_ok 52543 s415 a415 (by decide +kernel)
  have a417 : AllOK s417 := cons_ok 52527 s416 a416 (by decide +kernel)
  have a418 : AllOK s418 := cons_ok 52479 s417 a417 (by decide +kernel)
  have a419 : AllOK s419 := cons_ok 52475 s418 a418 (by decide +kernel)
  have a420 : AllOK s420 := cons_ok 52463 s419 a419 (by decide +kernel)
  have a421 : AllOK s421 := cons_ok 52455 s420 a420 (by decide +kernel)
  have a422 : AllOK s422 := cons_ok 52383 s421 a421 (by decide +kernel)
  have a423 : AllOK s423 := cons_ok 52379 s422 a422 (by decide +kernel)
  have a424 : AllOK s424 := cons_ok 52351 s423 a423 (by decide +kernel)
  have a425 : AllOK s425 := cons_ok 52327 s424 a424 (by decide +kernel)
  have a426 : AllOK s426 := cons_ok 52315 s425 a425 (by decide +kernel)
  have a427 : AllOK s427 := cons_ok 52255 s426 a426 (by decide +kernel)
  have a428 : AllOK s428 := cons_ok 52251 s427 a427 (by decide +kernel)
  have a429 : AllOK s429 := cons_ok 52223 s428 a428 (by decide +kernel)
  have a430 : AllOK s430 := cons_ok 52207 s429 a429 (by decide +kernel)
  have a431 : AllOK s431 := cons_ok 52159 s430 a430 (by decide +kernel)
  have a432 : AllOK s432 := cons_ok 52135 s431 a431 (by decide +kernel)
  have a433 : AllOK s433 := cons_ok 52095 s432 a432 (by decide +kernel)
  have a434 : AllOK s434 := cons_ok 52079 s433 a433 (by decide +kernel)
  have a435 : AllOK s435 := cons_ok 52039 s434 a434 (by decide +kernel)
  have a436 : AllOK s436 := cons_ok 51999 s435 a435 (by decide +kernel)
  have a437 : AllOK s437 := cons_ok 51995 s436 a436 (by decide +kernel)
  have a438 : AllOK s438 := cons_ok 51963 s437 a437 (by decide +kernel)
  have a439 : AllOK s439 := cons_ok 51943 s438 a438 (by decide +kernel)
  have a440 : AllOK s440 := cons_ok 51919 s439 a439 (by decide +kernel)
  have a441 : AllOK s441 := cons_ok 51903 s440 a440 (by decide +kernel)
  have a442 : AllOK s442 := cons_ok 51879 s441 a441 (by decide +kernel)
  have a443 : AllOK s443 := cons_ok 51867 s442 a442 (by decide +kernel)
  have a444 : AllOK s444 := cons_ok 51839 s443 a443 (by decide +kernel)
  have a445 : AllOK s445 := cons_ok 51823 s444 a444 (by decide +kernel)
  have a446 : AllOK s446 := cons_ok 51711 s445 a445 (by decide +kernel)
  have a447 : AllOK s447 := cons_ok 51695 s446 a446 (by decide +kernel)
  have a448 : AllOK s448 := cons_ok 51687 s447 a447 (by decide +kernel)
  have a449 : AllOK s449 := cons_ok 51679 s448 a448 (by decide +kernel)
  have a450 : AllOK s450 := cons_ok 51647 s449 a449 (by decide +kernel)
  have a451 : AllOK s451 := cons_ok 51615 s450 a450 (by decide +kernel)
  have a452 : AllOK s452 := cons_ok 51559 s451 a451 (by decide +kernel)
  have a453 : AllOK s453 := cons_ok 51527 s452 a452 (by decide +kernel)
  have a454 : AllOK s454 := cons_ok 51439 s453 a453 (by decide +kernel)
  have a455 : AllOK s455 := cons_ok 51367 s454 a454 (by decide +kernel)
  have a456 : AllOK s456 := cons_ok 51359 s455 a455 (by decide +kernel)
  have a457 : AllOK s457 := cons_ok 51327 s456 a456 (by decide +kernel)
  have a458 : AllOK s458 := cons_ok 51311 s457 a457 (by decide +kernel)
  have a459 : AllOK s459 := cons_ok 51303 s458 a458 (by decide +kernel)
  have a460 : AllOK s460 := cons_ok 51291 s459 a459 (by decide +kernel)
  have a461 : AllOK s461 := cons_ok 51263 s460 a460 (by decide +kernel)
  have a462 : AllOK s462 := cons_ok 51199 s461 a461 (by decide +kernel)
  have a463 : AllOK s463 := cons_ok 51195 s462 a462 (by decide +kernel)
  have a464 : AllOK s464 := cons_ok 51111 s463 a463 (by decide +kernel)
  have a465 : AllOK s465 := cons_ok 51071 s464 a464 (by decide +kernel)
  have a466 : AllOK s466 := cons_ok 51047 s465 a465 (by decide +kernel)
  have a467 : AllOK s467 := cons_ok 51035 s466 a466 (by decide +kernel)
  have a468 : AllOK s468 := cons_ok 51015 s467 a467 (by decide +kernel)
  have a469 : AllOK s469 := cons_ok 50971 s468 a468 (by decide +kernel)
  have a470 : AllOK s470 := cons_ok 50943 s469 a469 (by decide +kernel)
  have a471 : AllOK s471 := cons_ok 50927 s470 a470 (by decide +kernel)
  have a472 : AllOK s472 := cons_ok 50919 s471 a471 (by decide +kernel)
  have a473 : AllOK s473 := cons_ok 50895 s472 a472 (by decide +kernel)
  have a474 : AllOK s474 := cons_ok 50815 s473 a473 (by decide +kernel)
  have a475 : AllOK s475 := cons_ok 50791 s474 a474 (by decide +kernel)
  have a476 : AllOK s476 := cons_ok 50735 s475 a475 (by decide +kernel)
  have a477 : AllOK s477 := cons_ok 50687 s476 a476 (by decide +kernel)
  have a478 : AllOK s478 := cons_ok 50671 s477 a477 (by decide +kernel)
  have a479 : AllOK s479 := cons_ok 50655 s478 a478 (by decide +kernel)
  have a480 : AllOK s480 := cons_ok 50639 s479 a479 (by decide +kernel)
  have a481 : AllOK s481 := cons_ok 50623 s480 a480 (by decide +kernel)
  have a482 : AllOK s482 := cons_ok 50591 s481 a481 (by decide +kernel)
  have a483 : AllOK s483 := cons_ok 50559 s482 a482 (by decide +kernel)
  have a484 : AllOK s484 := cons_ok 50459 s483 a483 (by decide +kernel)
  have a485 : AllOK s485 := cons_ok 50431 s484 a484 (by decide +kernel)
  have a486 : AllOK s486 := cons_ok 50427 s485 a485 (by decide +kernel)
  have a487 : AllOK s487 := cons_ok 50415 s486 a486 (by decide +kernel)
  have a488 : AllOK s488 := cons_ok 50335 s487 a487 (by decide +kernel)
  have a489 : AllOK s489 := cons_ok 50331 s488 a488 (by decide +kernel)
  have a490 : AllOK s490 := cons_ok 50279 s489 a489 (by decide +kernel)
  have a491 : AllOK s491 := cons_ok 50247 s490 a490 (by decide +kernel)
  have a492 : AllOK s492 := cons_ok 50207 s491 a491 (by decide +kernel)
  have a493 : AllOK s493 := cons_ok 50203 s492 a492 (by decide +kernel)
  have a494 : AllOK s494 := cons_ok 50175 s493 a493 (by decide +kernel)
  have a495 : AllOK s495 := cons_ok 50159 s494 a494 (by decide +kernel)
  have a496 : AllOK s496 := cons_ok 50111 s495 a495 (by decide +kernel)
  have a497 : AllOK s497 := cons_ok 50079 s496 a496 (by decide +kernel)
  have a498 : AllOK s498 := cons_ok 50047 s497 a497 (by decide +kernel)
  have a499 : AllOK s499 := cons_ok 50023 s498 a498 (by decide +kernel)
  have a500 : AllOK s500 := cons_ok 50011 s499 a499 (by decide +kernel)
  have a501 : AllOK s501 := cons_ok 49991 s500 a500 (by decide +kernel)
  have a502 : AllOK s502 := cons_ok 49947 s501 a501 (by decide +kernel)
  have a503 : AllOK s503 := cons_ok 49919 s502 a502 (by decide +kernel)
  have a504 : AllOK s504 := cons_ok 49903 s503 a503 (by decide +kernel)
  have a505 : AllOK s505 := cons_ok 49895 s504 a504 (by decide +kernel)
  have a506 : AllOK s506 := cons_ok 49855 s505 a505 (by decide +kernel)
  have a507 : AllOK s507 := cons_ok 49823 s506 a506 (by decide +kernel)
  have a508 : AllOK s508 := cons_ok 49819 s507 a507 (by decide +kernel)
  have a509 : AllOK s509 := cons_ok 49791 s508 a508 (by decide +kernel)
  have a510 : AllOK s510 := cons_ok 49755 s509 a509 (by decide +kernel)
  have a511 : AllOK s511 := cons_ok 49711 s510 a510 (by decide +kernel)
  have a512 : AllOK s512 := cons_ok 49663 s511 a511 (by decide +kernel)
  have a513 : AllOK s513 := cons_ok 49647 s512 a512 (by decide +kernel)
  have a514 : AllOK s514 := cons_ok 49599 s513 a513 (by decide +kernel)
  have a515 : AllOK s515 := cons_ok 49479 s514 a514 (by decide +kernel)
  have a516 : AllOK s516 := cons_ok 49471 s515 a515 (by decide +kernel)
  have a517 : AllOK s517 := cons_ok 49435 s516 a516 (by decide +kernel)
  have a518 : AllOK s518 := cons_ok 49403 s517 a517 (by decide +kernel)
  have a519 : AllOK s519 := cons_ok 49391 s518 a518 (by decide +kernel)
  have a520 : AllOK s520 := cons_ok 49375 s519 a519 (by decide +kernel)
  have a521 : AllOK s521 := cons_ok 49319 s520 a520 (by decide +kernel)
  have a522 : AllOK s522 := cons_ok 49307 s521 a521 (by decide +kernel)
  have a523 : AllOK s523 := cons_ok 49279 s522 a522 (by decide +kernel)
  have a524 : AllOK s524 := cons_ok 49263 s523 a523 (by decide +kernel)
  have a525 : AllOK s525 := cons_ok 49243 s524 a524 (by decide +kernel)
  have a526 : AllOK s526 := cons_ok 49223 s525 a525 (by decide +kernel)
  have a527 : AllOK s527 := cons_ok 49199 s526 a526 (by decide +kernel)
  have a528 : AllOK s528 := cons_ok 49183 s527 a527 (by decide +kernel)
  have a529 : AllOK s529 := cons_ok 49179 s528 a528 (by decide +kernel)
  exact a529

set_option maxRecDepth 100000 in
theorem blk5 : AllOK s794 := by
  have a529 : AllOK s529 := blk6
  have a530 : AllOK s530 := cons_ok 49151 s529 a529 (by decide +kernel)
  have a531 : AllOK s531 := cons_ok 49147 s530 a530 (by decide +kernel)
  have a532 : AllOK s532 := cons_ok 49087 s531 a531 (by decide +kernel)
  have a533 : AllOK s533 := cons_ok 49023 s532 a532 (by decide +kernel)
  have a534 : AllOK s534 := cons_ok 48999 s533 a533 (by decide +kernel)
  have a535 : AllOK s535 := cons_ok 48959 s534 a534 (by decide +kernel)
  have a536 : AllOK s536 := cons_ok 48923 s535 a535 (by decide +kernel)
  have a537 : AllOK s537 := cons_ok 48895 s536 a536 (by decide +kernel)
  have a538 : AllOK s538 := cons_ok 48847 s537 a537 (by decide +kernel)
  have a539 : AllOK s539 := cons_ok 48831 s538 a538 (by decide +kernel)
  have a540 : AllOK s540 := cons_ok 48799 s539 a539 (by decide +kernel)
  have a541 : AllOK s541 := cons_ok 48767 s540 a540 (by decide +kernel)
  have a542 : AllOK s542 := cons_ok 48743 s541 a541 (by decide +kernel)
  have a543 : AllOK s543 := cons_ok 48671 s542 a542 (by decide +kernel)
  have a544 : AllOK s544 := cons_ok 48667 s543 a543 (by decide +kernel)
  have a545 : AllOK s545 := cons_ok 48639 s544 a544 (by decide +kernel)
  have a546 : AllOK s546 := cons_ok 48623 s545 a545 (by decide +kernel)
  have a547 : AllOK s547 := cons_ok 48575 s546 a546 (by decide +kernel)
  have a548 : AllOK s548 := cons_ok 48543 s547 a547 (by decide +kernel)
  have a549 : AllOK s549 := cons_ok 48539 s548 a548 (by decide +kernel)
  have a550 : AllOK s550 := cons_ok 48511 s549 a549 (by decide +kernel)
  have a551 : AllOK s551 := cons_ok 48487 s550 a550 (by decide +kernel)
  have a552 : AllOK s552 := cons_ok 48447 s551 a551 (by decide +kernel)
  have a553 : AllOK s553 := cons_ok 48431 s552 a552 (by decide +kernel)
  have a554 : AllOK s554 := cons_ok 48411 s553 a553 (by decide +kernel)
  have a555 : AllOK s555 := cons_ok 48383 s554 a554 (by decide +kernel)
  have a556 : AllOK s556 := cons_ok 48367 s555 a555 (by decide +kernel)
  have a557 : AllOK s557 := cons_ok 48319 s556 a556 (by decide +kernel)
  have a558 : AllOK s558 := cons_ok 48287 s557 a557 (by decide +kernel)
  have a559 : AllOK s559 := cons_ok 48283 s558 a558 (by decide +kernel)
  have a560 : AllOK s560 := cons_ok 48255 s559 a559 (by decide +kernel)
  have a561 : AllOK s561 := cons_ok 48239 s560 a560 (by decide +kernel)
  have a562 : AllOK s562 := cons_ok 48231 s561 a561 (by decide +kernel)
  have a563 : AllOK s563 := cons_ok 48191 s562 a562 (by decide +kernel)
  have a564 : AllOK s564 := cons_ok 48159 s563 a563 (by decide +kernel)
  have a565 : AllOK s565 := cons_ok 48127 s564 a564 (by decide +kernel)
  have a566 : AllOK s566 := cons_ok 48123 s565 a565 (by decide +kernel)
  have a567 : AllOK s567 := cons_ok 47999 s566 a566 (by decide +kernel)
  have a568 : AllOK s568 := cons_ok 47975 s567 a567 (by decide +kernel)
  have a569 : AllOK s569 := cons_ok 47935 s568 a568 (by decide +kernel)
  have a570 : AllOK s570 := cons_ok 47903 s569 a569 (by decide +kernel)
  have a571 : AllOK s571 := cons_ok 47899 s570 a570 (by decide +kernel)
  have a572 : AllOK s572 := cons_ok 47871 s571 a571 (by decide +kernel)
  have a573 : AllOK s573 := cons_ok 47867 s572 a572 (by decide +kernel)
  have a574 : AllOK s574 := cons_ok 47855 s573 a573 (by decide +kernel)
  have a575 : AllOK s575 := cons_ok 47847 s574 a574 (by decide +kernel)
  have a576 : AllOK s576 := cons_ok 47823 s575 a575 (by decide +kernel)
  have a577 : AllOK s577 := cons_ok 47783 s576 a576 (by decide +kernel)
  have a578 : AllOK s578 := cons_ok 47771 s577 a577 (by decide +kernel)
  have a579 : AllOK s579 := cons_ok 47743 s578 a578 (by decide +kernel)
  have a580 : AllOK s580 := cons_ok 47727 s579 a579 (by decide +kernel)
  have a581 : AllOK s581 := cons_ok 47719 s580 a580 (by decide +kernel)
  have a582 : AllOK s582 := cons_ok 47615 s581 a581 (by decide +kernel)
  have a583 : AllOK s583 := cons_ok 47599 s582 a582 (by decide +kernel)
  have a584 : AllOK s584 := cons_ok 47583 s583 a583 (by decide +kernel)
  have a585 : AllOK s585 := cons_ok 47551 s584 a584 (by decide +kernel)
  have a586 : AllOK s586 := cons_ok 47515 s585 a585 (by decide +kernel)
  have a587 : AllOK s587 := cons_ok 47463 s586 a586 (by decide +kernel)
  have a588 : AllOK s588 := cons_ok 47431 s587 a587 (by decide +kernel)
  have a589 : AllOK s589 := cons_ok 47359 s588 a588 (by decide +kernel)
  have a590 : AllOK s590 := cons_ok 47355 s589 a589 (by decide +kernel)
  have a591 : AllOK s591 := cons_ok 47343 s590 a590 (by decide +kernel)
  have a592 : AllOK s592 := cons_ok 47311 s591 a591 (by decide +kernel)
  have a593 : AllOK s593 := cons_ok 47271 s592 a592 (by decide +kernel)
  have a594 : AllOK s594 := cons_ok 47263 s593 a593 (by decide +kernel)
  have a595 : AllOK s595 := cons_ok 47215 s594 a594 (by decide +kernel)
  have a596 : AllOK s596 := cons_ok 47195 s595 a595 (by decide +kernel)
  have a597 : AllOK s597 := cons_ok 47151 s596 a596 (by decide +kernel)
  have a598 : AllOK s598 := cons_ok 47135 s597 a597 (by decide +kernel)
  have a599 : AllOK s599 := cons_ok 47131 s598 a598 (by decide +kernel)
  have a600 : AllOK s600 := cons_ok 47103 s599 a599 (by decide +kernel)
  have a601 : AllOK s601 := cons_ok 47071 s600 a600 (by decide +kernel)
  have a602 : AllOK s602 := cons_ok 47015 s601 a601 (by decide +kernel)
  have a603 : AllOK s603 := cons_ok 46975 s602 a602 (by decide +kernel)
  have a604 : AllOK s604 := cons_ok 46959 s603 a603 (by decide +kernel)
  have a605 : AllOK s605 := cons_ok 46951 s604 a604 (by decide +kernel)
  have a606 : AllOK s606 := cons_ok 46875 s605 a605 (by decide +kernel)
  have a607 : AllOK s607 := cons_ok 46847 s606 a606 (by decide +kernel)
  have a608 : AllOK s608 := cons_ok 46823 s607 a607 (by decide +kernel)
  have a609 : AllOK s609 := cons_ok 46783 s608 a608 (by decide +kernel)
  have a610 : AllOK s610 := cons_ok 46751 s609 a609 (by decide +kernel)
  have a611 : AllOK s611 := cons_ok 46719 s610 a610 (by decide +kernel)
  have a612 : AllOK s612 := cons_ok 46695 s611 a611 (by decide +kernel)
  have a613 : AllOK s613 := cons_ok 46639 s612 a612 (by decide +kernel)
  have a614 : AllOK s614 := cons_ok 46623 s613 a613 (by decide +kernel)
  have a615 : AllOK s615 := cons_ok 46591 s614 a614 (by decide +kernel)
  have a616 : AllOK s616 := cons_ok 46559 s615 a615 (by decide +kernel)
  have a617 : AllOK s617 := cons_ok 46543 s616 a616 (by decide +kernel)
  have a618 : AllOK s618 := cons_ok 46527 s617 a617 (by decide +kernel)
  have a619 : AllOK s619 := cons_ok 46495 s618 a618 (by decide +kernel)
  have a620 : AllOK s620 := cons_ok 46439 s619 a619 (by decide +kernel)
  have a621 : AllOK s621 := cons_ok 46383 s620 a620 (by decide +kernel)
  have a622 : AllOK s622 := cons_ok 46363 s621 a621 (by decide +kernel)
  have a623 : AllOK s623 := cons_ok 46319 s622 a622 (by decide +kernel)
  have a624 : AllOK s624 := cons_ok 46311 s623 a623 (by decide +kernel)
  have a625 : AllOK s625 := cons_ok 46303 s624 a624 (by decide +kernel)
  have a626 : AllOK s626 := cons_ok 46271 s625 a625 (by decide +kernel)
  have a627 : AllOK s627 := cons_ok 46239 s626 a626 (by decide +kernel)
  have a628 : AllOK s628 := cons_ok 46207 s627 a627 (by decide +kernel)
  have a629 : AllOK s629 := cons_ok 46191 s628 a628 (by decide +kernel)
  have a630 : AllOK s630 := cons_ok 46183 s629 a629 (by decide +kernel)
  have a631 : AllOK s631 := cons_ok 46171 s630 a630 (by decide +kernel)
  have a632 : AllOK s632 := cons_ok 46111 s631 a631 (by decide +kernel)
  have a633 : AllOK s633 := cons_ok 46107 s632 a632 (by decide +kernel)
  have a634 : AllOK s634 := cons_ok 46079 s633 a633 (by decide +kernel)
  have a635 : AllOK s635 := cons_ok 46047 s634 a634 (by decide +kernel)
  have a636 : AllOK s636 := cons_ok 46015 s635 a635 (by decide +kernel)
  have a637 : AllOK s637 := cons_ok 45951 s636 a636 (by decide +kernel)
  have a638 : AllOK s638 := cons_ok 45927 s637 a637 (by decide +kernel)
  have a639 : AllOK s639 := cons_ok 45895 s638 a638 (by decide +kernel)
  have a640 : AllOK s640 := cons_ok 45823 s639 a639 (by decide +kernel)
  have a641 : AllOK s641 := cons_ok 45807 s640 a640 (by decide +kernel)
  have a642 : AllOK s642 := cons_ok 45759 s641 a641 (by decide +kernel)
  have a643 : AllOK s643 := cons_ok 45727 s642 a642 (by decide +kernel)
  have a644 : AllOK s644 := cons_ok 45723 s643 a643 (by decide +kernel)
  have a645 : AllOK s645 := cons_ok 45695 s644 a644 (by decide +kernel)
  have a646 : AllOK s646 := cons_ok 45659 s645 a645 (by decide +kernel)
  have a647 : AllOK s647 := cons_ok 45615 s646 a646 (by decide +kernel)
  have a648 : AllOK s648 := cons_ok 45567 s647 a647 (by decide +kernel)
  have a649 : AllOK s649 := cons_ok 45551 s648 a648 (by decide +kernel)
  have a650 : AllOK s650 := cons_ok 45543 s649 a649 (by decide +kernel)
  have a651 : AllOK s651 := cons_ok 45471 s650 a650 (by decide +kernel)
  have a652 : AllOK s652 := cons_ok 45383 s651 a651 (by decide +kernel)
  have a653 : AllOK s653 := cons_ok 45375 s652 a652 (by decide +kernel)
  have a654 : AllOK s654 := cons_ok 45307 s653 a653 (by decide +kernel)
  have a655 : AllOK s655 := cons_ok 45295 s654 a654 (by decide +kernel)
  have a656 : AllOK s656 := cons_ok 45263 s655 a655 (by decide +kernel)
  have a657 : AllOK s657 := cons_ok 45247 s656 a656 (by decide +kernel)
  have a658 : AllOK s658 := cons_ok 45215 s657 a657 (by decide +kernel)
  have a659 : AllOK s659 := cons_ok 45167 s658 a658 (by decide +kernel)
  have a660 : AllOK s660 := cons_ok 45147 s659 a659 (by decide +kernel)
  have a661 : AllOK s661 := cons_ok 45127 s660 a660 (by decide +kernel)
  have a662 : AllOK s662 := cons_ok 45087 s661 a661 (by decide +kernel)
  have a663 : AllOK s663 := cons_ok 45055 s662 a662 (by decide +kernel)
  have a664 : AllOK s664 := cons_ok 44991 s663 a663 (by decide +kernel)
  have a665 : AllOK s665 := cons_ok 44967 s664 a664 (by decide +kernel)
  have a666 : AllOK s666 := cons_ok 44903 s665 a665 (by decide +kernel)
  have a667 : AllOK s667 := cons_ok 44891 s666 a666 (by decide +kernel)
  have a668 : AllOK s668 := cons_ok 44827 s667 a667 (by decide +kernel)
  have a669 : AllOK s669 := cons_ok 44799 s668 a668 (by decide +kernel)
  have a670 : AllOK s670 := cons_ok 44783 s669 a669 (by decide +kernel)
  have a671 : AllOK s671 := cons_ok 44775 s670 a670 (by decide +kernel)
  have a672 : AllOK s672 := cons_ok 44751 s671 a671 (by decide +kernel)
  have a673 : AllOK s673 := cons_ok 44703 s672 a672 (by decide +kernel)
  have a674 : AllOK s674 := cons_ok 44671 s673 a673 (by decide +kernel)
  have a675 : AllOK s675 := cons_ok 44655 s674 a674 (by decide +kernel)
  have a676 : AllOK s676 := cons_ok 44591 s675 a675 (by decide +kernel)
  have a677 : AllOK s677 := cons_ok 44571 s676 a676 (by decide +kernel)
  have a678 : AllOK s678 := cons_ok 44543 s677 a677 (by decide +kernel)
  have a679 : AllOK s679 := cons_ok 44527 s678 a678 (by decide +kernel)
  have a680 : AllOK s680 := cons_ok 44495 s679 a679 (by decide +kernel)
  have a681 : AllOK s681 := cons_ok 44479 s680 a680 (by decide +kernel)
  have a682 : AllOK s682 := cons_ok 44391 s681 a681 (by decide +kernel)
  have a683 : AllOK s683 := cons_ok 44351 s682 a682 (by decide +kernel)
  have a684 : AllOK s684 := cons_ok 44315 s683 a683 (by decide +kernel)
  have a685 : AllOK s685 := cons_ok 44287 s684 a684 (by decide +kernel)
  have a686 : AllOK s686 := cons_ok 44283 s685 a685 (by decide +kernel)
  have a687 : AllOK s687 := cons_ok 44271 s686 a686 (by decide +kernel)
  have a688 : AllOK s688 := cons_ok 44263 s687 a687 (by decide +kernel)
  have a689 : AllOK s689 := cons_ok 44199 s688 a688 (by decide +kernel)
  have a690 : AllOK s690 := cons_ok 44191 s689 a689 (by decide +kernel)
  have a691 : AllOK s691 := cons_ok 44187 s690 a690 (by decide +kernel)
  have a692 : AllOK s692 := cons_ok 44159 s691 a691 (by decide +kernel)
  have a693 : AllOK s693 := cons_ok 44135 s692 a692 (by decide +kernel)
  have a694 : AllOK s694 := cons_ok 44123 s693 a693 (by decide +kernel)
  have a695 : AllOK s695 := cons_ok 44063 s694 a694 (by decide +kernel)
  have a696 : AllOK s696 := cons_ok 44059 s695 a695 (by decide +kernel)
  have a697 : AllOK s697 := cons_ok 44031 s696 a696 (by decide +kernel)
  have a698 : AllOK s698 := cons_ok 44015 s697 a697 (by decide +kernel)
  have a699 : AllOK s699 := cons_ok 43943 s698 a698 (by decide +kernel)
  have a700 : AllOK s700 := cons_ok 43903 s699 a699 (by decide +kernel)
  have a701 : AllOK s701 := cons_ok 43879 s700 a700 (by decide +kernel)
  have a702 : AllOK s702 := cons_ok 43839 s701 a701 (by decide +kernel)
  have a703 : AllOK s703 := cons_ok 43807 s702 a702 (by decide +kernel)
  have a704 : AllOK s704 := cons_ok 43803 s703 a703 (by decide +kernel)
  have a705 : AllOK s705 := cons_ok 43771 s704 a704 (by decide +kernel)
  have a706 : AllOK s706 := cons_ok 43759 s705 a705 (by decide +kernel)
  have a707 : AllOK s707 := cons_ok 43751 s706 a706 (by decide +kernel)
  have a708 : AllOK s708 := cons_ok 43727 s707 a707 (by decide +kernel)
  have a709 : AllOK s709 := cons_ok 43711 s708 a708 (by decide +kernel)
  have a710 : AllOK s710 := cons_ok 43687 s709 a709 (by decide +kernel)
  have a711 : AllOK s711 := cons_ok 43679 s710 a710 (by decide +kernel)
  have a712 : AllOK s712 := cons_ok 43675 s711 a711 (by decide +kernel)
  have a713 : AllOK s713 := cons_ok 43647 s712 a712 (by decide +kernel)
  have a714 : AllOK s714 := cons_ok 43519 s713 a713 (by decide +kernel)
  have a715 : AllOK s715 := cons_ok 43495 s714 a714 (by decide +kernel)
  have a716 : AllOK s716 := cons_ok 43487 s715 a715 (by decide +kernel)
  have a717 : AllOK s717 := cons_ok 43455 s716 a716 (by decide +kernel)
  have a718 : AllOK s718 := cons_ok 43419 s717 a717 (by decide +kernel)
  have a719 : AllOK s719 := cons_ok 43367 s718 a718 (by decide +kernel)
  have a720 : AllOK s720 := cons_ok 43327 s719 a719 (by decide +kernel)
  have a721 : AllOK s721 := cons_ok 43263 s720 a720 (by decide +kernel)
  have a722 : AllOK s722 := cons_ok 43259 s721 a721 (by decide +kernel)
  have a723 : AllOK s723 := cons_ok 43247 s722 a722 (by decide +kernel)
  have a724 : AllOK s724 := cons_ok 43239 s723 a723 (by decide +kernel)
  have a725 : AllOK s725 := cons_ok 43175 s724 a724 (by decide +kernel)
  have a726 : AllOK s726 := cons_ok 43167 s725 a725 (by decide +kernel)
  have a727 : AllOK s727 := cons_ok 43135 s726 a726 (by decide +kernel)
  have a728 : AllOK s728 := cons_ok 43119 s727 a727 (by decide +kernel)
  have a729 : AllOK s729 := cons_ok 43099 s728 a728 (by decide +kernel)
  have a730 : AllOK s730 := cons_ok 43079 s729 a729 (by decide +kernel)
  have a731 : AllOK s731 := cons_ok 43007 s730 a730 (by decide +kernel)
  have a732 : AllOK s732 := cons_ok 43003 s731 a731 (by decide +kernel)
  have a733 : AllOK s733 := cons_ok 42919 s732 a732 (by decide +kernel)
  have a734 : AllOK s734 := cons_ok 42879 s733 a733 (by decide +kernel)
  have a735 : AllOK s735 := cons_ok 42863 s734 a734 (by decide +kernel)
  have a736 : AllOK s736 := cons_ok 42855 s735 a735 (by decide +kernel)
  have a737 : AllOK s737 := cons_ok 42779 s736 a736 (by decide +kernel)
  have a738 : AllOK s738 := cons_ok 42751 s737 a737 (by decide +kernel)
  have a739 : AllOK s739 := cons_ok 42735 s738 a738 (by decide +kernel)
  have a740 : AllOK s740 := cons_ok 42703 s739 a739 (by decide +kernel)
  have a741 : AllOK s741 := cons_ok 42655 s740 a740 (by decide +kernel)
  have a742 : AllOK s742 := cons_ok 42623 s741 a741 (by decide +kernel)
  have a743 : AllOK s743 := cons_ok 42599 s742 a742 (by decide +kernel)
  have a744 : AllOK s744 := cons_ok 42587 s743 a743 (by decide +kernel)
  have a745 : AllOK s745 := cons_ok 42543 s744 a744 (by decide +kernel)
  have a746 : AllOK s746 := cons_ok 42495 s745 a745 (by decide +kernel)
  have a747 : AllOK s747 := cons_ok 42463 s746 a746 (by decide +kernel)
  have a748 : AllOK s748 := cons_ok 42431 s747 a747 (by decide +kernel)
  have a749 : AllOK s749 := cons_ok 42399 s748 a748 (by decide +kernel)
  have a750 : AllOK s750 := cons_ok 42367 s749 a749 (by decide +kernel)
  have a751 : AllOK s751 := cons_ok 42311 s750 a750 (by decide +kernel)
  have a752 : AllOK s752 := cons_ok 42267 s751 a751 (by decide +kernel)
  have a753 : AllOK s753 := cons_ok 42235 s752 a752 (by decide +kernel)
  have a754 : AllOK s754 := cons_ok 42223 s753 a753 (by decide +kernel)
  have a755 : AllOK s755 := cons_ok 42111 s754 a754 (by decide +kernel)
  have a756 : AllOK s756 := cons_ok 42087 s755 a755 (by decide +kernel)
  have a757 : AllOK s757 := cons_ok 42055 s756 a756 (by decide +kernel)
  have a758 : AllOK s758 := cons_ok 42015 s757 a757 (by decide +kernel)
  have a759 : AllOK s759 := cons_ok 42011 s758 a758 (by decide +kernel)
  have a760 : AllOK s760 := cons_ok 41983 s759 a759 (by decide +kernel)
  have a761 : AllOK s761 := cons_ok 41967 s760 a760 (by decide +kernel)
  have a762 : AllOK s762 := cons_ok 41951 s761 a761 (by decide +kernel)
  have a763 : AllOK s763 := cons_ok 41919 s762 a762 (by decide +kernel)
  have a764 : AllOK s764 := cons_ok 41887 s763 a763 (by decide +kernel)
  have a765 : AllOK s765 := cons_ok 41831 s764 a764 (by decide +kernel)
  have a766 : AllOK s766 := cons_ok 41799 s765 a765 (by decide +kernel)
  have a767 : AllOK s767 := cons_ok 41791 s766 a766 (by decide +kernel)
  have a768 : AllOK s768 := cons_ok 41755 s767 a767 (by decide +kernel)
  have a769 : AllOK s769 := cons_ok 41727 s768 a768 (by decide +kernel)
  have a770 : AllOK s770 := cons_ok 41711 s769 a769 (by decide +kernel)
  have a771 : AllOK s771 := cons_ok 41703 s770 a770 (by decide +kernel)
  have a772 : AllOK s772 := cons_ok 41663 s771 a771 (by decide +kernel)
  have a773 : AllOK s773 := cons_ok 41631 s772 a772 (by decide +kernel)
  have a774 : AllOK s774 := cons_ok 41599 s773 a773 (by decide +kernel)
  have a775 : AllOK s775 := cons_ok 41519 s774 a774 (by decide +kernel)
  have a776 : AllOK s776 := cons_ok 41471 s775 a775 (by decide +kernel)
  have a777 : AllOK s777 := cons_ok 41455 s776 a776 (by decide +kernel)
  have a778 : AllOK s778 := cons_ok 41439 s777 a777 (by decide +kernel)
  have a779 : AllOK s779 := cons_ok 41407 s778 a778 (by decide +kernel)
  have a780 : AllOK s780 := cons_ok 41375 s779 a779 (by decide +kernel)
  have a781 : AllOK s781 := cons_ok 41371 s780 a780 (by decide +kernel)
  have a782 : AllOK s782 := cons_ok 41319 s781 a781 (by decide +kernel)
  have a783 : AllOK s783 := cons_ok 41287 s782 a782 (by decide +kernel)
  have a784 : AllOK s784 := cons_ok 41279 s783 a783 (by decide +kernel)
  have a785 : AllOK s785 := cons_ok 41211 s784 a784 (by decide +kernel)
  have a786 : AllOK s786 := cons_ok 41127 s785 a785 (by decide +kernel)
  have a787 : AllOK s787 := cons_ok 41119 s786 a786 (by decide +kernel)
  have a788 : AllOK s788 := cons_ok 41087 s787 a787 (by decide +kernel)
  have a789 : AllOK s789 := cons_ok 41071 s788 a788 (by decide +kernel)
  have a790 : AllOK s790 := cons_ok 41051 s789 a789 (by decide +kernel)
  have a791 : AllOK s791 := cons_ok 41031 s790 a790 (by decide +kernel)
  have a792 : AllOK s792 := cons_ok 41007 s791 a791 (by decide +kernel)
  have a793 : AllOK s793 := cons_ok 40991 s792 a792 (by decide +kernel)
  have a794 : AllOK s794 := cons_ok 40987 s793 a793 (by decide +kernel)
  exact a794

set_option maxRecDepth 100000 in
theorem blk4 : AllOK s1056 := by
  have a794 : AllOK s794 := blk5
  have a795 : AllOK s795 := cons_ok 40959 s794 a794 (by decide +kernel)
  have a796 : AllOK s796 := cons_ok 40895 s795 a795 (by decide +kernel)
  have a797 : AllOK s797 := cons_ok 40863 s796 a796 (by decide +kernel)
  have a798 : AllOK s798 := cons_ok 40807 s797 a797 (by decide +kernel)
  have a799 : AllOK s799 := cons_ok 40795 s798 a798 (by decide +kernel)
  have a800 : AllOK s800 := cons_ok 40767 s799 a799 (by decide +kernel)
  have a801 : AllOK s801 := cons_ok 40731 s800 a800 (by decide +kernel)
  have a802 : AllOK s802 := cons_ok 40703 s801 a801 (by decide +kernel)
  have a803 : AllOK s803 := cons_ok 40699 s802 a802 (by decide +kernel)
  have a804 : AllOK s804 := cons_ok 40655 s803 a803 (by decide +kernel)
  have a805 : AllOK s805 := cons_ok 40639 s804 a804 (by decide +kernel)
  have a806 : AllOK s806 := cons_ok 40607 s805 a805 (by decide +kernel)
  have a807 : AllOK s807 := cons_ok 40603 s806 a806 (by decide +kernel)
  have a808 : AllOK s808 := cons_ok 40575 s807 a807 (by decide +kernel)
  have a809 : AllOK s809 := cons_ok 40479 s808 a808 (by decide +kernel)
  have a810 : AllOK s810 := cons_ok 40475 s809 a809 (by decide +kernel)
  have a811 : AllOK s811 := cons_ok 40447 s810 a810 (by decide +kernel)
  have a812 : AllOK s812 := cons_ok 40431 s811 a811 (by decide +kernel)
  have a813 : AllOK s813 := cons_ok 40383 s812 a812 (by decide +kernel)
  have a814 : AllOK s814 := cons_ok 40347 s813 a813 (by decide +kernel)
  have a815 : AllOK s815 := cons_ok 40319 s814 a814 (by decide +kernel)
  have a816 : AllOK s816 := cons_ok 40295 s815 a815 (by decide +kernel)
  have a817 : AllOK s817 := cons_ok 40239 s816 a816 (by decide +kernel)
  have a818 : AllOK s818 := cons_ok 40219 s817 a817 (by decide +kernel)
  have a819 : AllOK s819 := cons_ok 40191 s818 a818 (by decide +kernel)
  have a820 : AllOK s820 := cons_ok 40175 s819 a819 (by decide +kernel)
  have a821 : AllOK s821 := cons_ok 40127 s820 a820 (by decide +kernel)
  have a822 : AllOK s822 := cons_ok 40103 s821 a821 (by decide +kernel)
  have a823 : AllOK s823 := cons_ok 40095 s822 a822 (by decide +kernel)
  have a824 : AllOK s824 := cons_ok 40091 s823 a823 (by decide +kernel)
  have a825 : AllOK s825 := cons_ok 40063 s824 a824 (by decide +kernel)
  have a826 : AllOK s826 := cons_ok 40047 s825 a825 (by decide +kernel)
  have a827 : AllOK s827 := cons_ok 39999 s826 a826 (by decide +kernel)
  have a828 : AllOK s828 := cons_ok 39963 s827 a827 (by decide +kernel)
  have a829 : AllOK s829 := cons_ok 39935 s828 a828 (by decide +kernel)
  have a830 : AllOK s830 := cons_ok 39903 s829 a829 (by decide +kernel)
  have a831 : AllOK s831 := cons_ok 39871 s830 a830 (by decide +kernel)
  have a832 : AllOK s832 := cons_ok 39807 s831 a831 (by decide +kernel)
  have a833 : AllOK s833 := cons_ok 39783 s832 a832 (by decide +kernel)
  have a834 : AllOK s834 := cons_ok 39743 s833 a833 (by decide +kernel)
  have a835 : AllOK s835 := cons_ok 39711 s834 a834 (by decide +kernel)
  have a836 : AllOK s836 := cons_ok 39707 s835 a835 (by decide +kernel)
  have a837 : AllOK s837 := cons_ok 39679 s836 a836 (by decide +kernel)
  have a838 : AllOK s838 := cons_ok 39663 s837 a837 (by decide +kernel)
  have a839 : AllOK s839 := cons_ok 39655 s838 a838 (by decide +kernel)
  have a840 : AllOK s840 := cons_ok 39631 s839 a839 (by decide +kernel)
  have a841 : AllOK s841 := cons_ok 39591 s840 a840 (by decide +kernel)
  have a842 : AllOK s842 := cons_ok 39579 s841 a841 (by decide +kernel)
  have a843 : AllOK s843 := cons_ok 39471 s842 a842 (by decide +kernel)
  have a844 : AllOK s844 := cons_ok 39423 s843 a843 (by decide +kernel)
  have a845 : AllOK s845 := cons_ok 39407 s844 a844 (by decide +kernel)
  have a846 : AllOK s846 := cons_ok 39391 s845 a845 (by decide +kernel)
  have a847 : AllOK s847 := cons_ok 39359 s846 a846 (by decide +kernel)
  have a848 : AllOK s848 := cons_ok 39323 s847 a847 (by decide +kernel)
  have a849 : AllOK s849 := cons_ok 39239 s848 a848 (by decide +kernel)
  have a850 : AllOK s850 := cons_ok 39231 s849 a849 (by decide +kernel)
  have a851 : AllOK s851 := cons_ok 39167 s850 a850 (by decide +kernel)
  have a852 : AllOK s852 := cons_ok 39163 s851 a851 (by decide +kernel)
  have a853 : AllOK s853 := cons_ok 39151 s852 a852 (by decide +kernel)
  have a854 : AllOK s854 := cons_ok 39119 s853 a853 (by decide +kernel)
  have a855 : AllOK s855 := cons_ok 39079 s854 a854 (by decide +kernel)
  have a856 : AllOK s856 := cons_ok 39071 s855 a855 (by decide +kernel)
  have a857 : AllOK s857 := cons_ok 39015 s856 a856 (by decide +kernel)
  have a858 : AllOK s858 := cons_ok 39003 s857 a857 (by decide +kernel)
  have a859 : AllOK s859 := cons_ok 38975 s858 a858 (by decide +kernel)
  have a860 : AllOK s860 := cons_ok 38959 s859 a859 (by decide +kernel)
  have a861 : AllOK s861 := cons_ok 38939 s860 a860 (by decide +kernel)
  have a862 : AllOK s862 := cons_ok 38911 s861 a861 (by decide +kernel)
  have a863 : AllOK s863 := cons_ok 38907 s862 a862 (by decide +kernel)
  have a864 : AllOK s864 := cons_ok 38879 s863 a863 (by decide +kernel)
  have a865 : AllOK s865 := cons_ok 38823 s864 a864 (by decide +kernel)
  have a866 : AllOK s866 := cons_ok 38783 s865 a865 (by decide +kernel)
  have a867 : AllOK s867 := cons_ok 38767 s866 a866 (by decide +kernel)
  have a868 : AllOK s868 := cons_ok 38759 s867 a867 (by decide +kernel)
  have a869 : AllOK s869 := cons_ok 38683 s868 a868 (by decide +kernel)
  have a870 : AllOK s870 := cons_ok 38655 s869 a869 (by decide +kernel)
  have a871 : AllOK s871 := cons_ok 38631 s870 a870 (by decide +kernel)
  have a872 : AllOK s872 := cons_ok 38591 s871 a871 (by decide +kernel)
  have a873 : AllOK s873 := cons_ok 38559 s872 a872 (by decide +kernel)
  have a874 : AllOK s874 := cons_ok 38527 s873 a873 (by decide +kernel)
  have a875 : AllOK s875 := cons_ok 38503 s874 a874 (by decide +kernel)
  have a876 : AllOK s876 := cons_ok 38447 s875 a875 (by decide +kernel)
  have a877 : AllOK s877 := cons_ok 38431 s876 a876 (by decide +kernel)
  have a878 : AllOK s878 := cons_ok 38351 s877 a877 (by decide +kernel)
  have a879 : AllOK s879 := cons_ok 38335 s878 a878 (by decide +kernel)
  have a880 : AllOK s880 := cons_ok 38303 s879 a879 (by decide +kernel)
  have a881 : AllOK s881 := cons_ok 38247 s880 a880 (by decide +kernel)
  have a882 : AllOK s882 := cons_ok 38215 s881 a881 (by decide +kernel)
  have a883 : AllOK s883 := cons_ok 38191 s882 a882 (by decide +kernel)
  have a884 : AllOK s884 := cons_ok 38143 s883 a883 (by decide +kernel)
  have a885 : AllOK s885 := cons_ok 38127 s884 a884 (by decide +kernel)
  have a886 : AllOK s886 := cons_ok 38119 s885 a885 (by decide +kernel)
  have a887 : AllOK s887 := cons_ok 38111 s886 a886 (by decide +kernel)
  have a888 : AllOK s888 := cons_ok 38055 s887 a887 (by decide +kernel)
  have a889 : AllOK s889 := cons_ok 38015 s888 a888 (by decide +kernel)
  have a890 : AllOK s890 := cons_ok 37991 s889 a889 (by decide +kernel)
  have a891 : AllOK s891 := cons_ok 37979 s890 a890 (by decide +kernel)
  have a892 : AllOK s892 := cons_ok 37935 s891 a891 (by decide +kernel)
  have a893 : AllOK s893 := cons_ok 37919 s892 a892 (by decide +kernel)
  have a894 : AllOK s894 := cons_ok 37915 s893 a893 (by decide +kernel)
  have a895 : AllOK s895 := cons_ok 37887 s894 a894 (by decide +kernel)
  have a896 : AllOK s896 := cons_ok 37855 s895 a895 (by decide +kernel)
  have a897 : AllOK s897 := cons_ok 37823 s896 a896 (by decide +kernel)
  have a898 : AllOK s898 := cons_ok 37759 s897 a897 (by decide +kernel)
  have a899 : AllOK s899 := cons_ok 37703 s898 a898 (by decide +kernel)
  have a900 : AllOK s900 := cons_ok 37663 s899 a899 (by decide +kernel)
  have a901 : AllOK s901 := cons_ok 37659 s900 a900 (by decide +kernel)
  have a902 : AllOK s902 := cons_ok 37631 s901 a901 (by decide +kernel)
  have a903 : AllOK s903 := cons_ok 37615 s902 a902 (by decide +kernel)
  have a904 : AllOK s904 := cons_ok 37583 s903 a903 (by decide +kernel)
  have a905 : AllOK s905 := cons_ok 37567 s904 a904 (by decide +kernel)
  have a906 : AllOK s906 := cons_ok 37543 s905 a905 (by decide +kernel)
  have a907 : AllOK s907 := cons_ok 37535 s906 a906 (by decide +kernel)
  have a908 : AllOK s908 := cons_ok 37531 s907 a907 (by decide +kernel)
  have a909 : AllOK s909 := cons_ok 37503 s908 a908 (by decide +kernel)
  have a910 : AllOK s910 := cons_ok 37403 s909 a909 (by decide +kernel)
  have a911 : AllOK s911 := cons_ok 37375 s910 a910 (by decide +kernel)
  have a912 : AllOK s912 := cons_ok 37359 s911 a911 (by decide +kernel)
  have a913 : AllOK s913 := cons_ok 37351 s912 a912 (by decide +kernel)
  have a914 : AllOK s914 := cons_ok 37343 s913 a913 (by decide +kernel)
  have a915 : AllOK s915 := cons_ok 37279 s914 a914 (by decide +kernel)
  have a916 : AllOK s916 := cons_ok 37191 s915 a915 (by decide +kernel)
  have a917 : AllOK s917 := cons_ok 37183 s916 a916 (by decide +kernel)
  have a918 : AllOK s918 := cons_ok 37147 s917 a917 (by decide +kernel)
  have a919 : AllOK s919 := cons_ok 37115 s918 a918 (by decide +kernel)
  have a920 : AllOK s920 := cons_ok 37103 s919 a919 (by decide +kernel)
  have a921 : AllOK s921 := cons_ok 37087 s920 a920 (by decide +kernel)
  have a922 : AllOK s922 := cons_ok 37071 s921 a921 (by decide +kernel)
  have a923 : AllOK s923 := cons_ok 37031 s922 a922 (by decide +kernel)
  have a924 : AllOK s924 := cons_ok 37023 s923 a923 (by decide +kernel)
  have a925 : AllOK s925 := cons_ok 36975 s924 a924 (by decide +kernel)
  have a926 : AllOK s926 := cons_ok 36935 s925 a925 (by decide +kernel)
  have a927 : AllOK s927 := cons_ok 36895 s926 a926 (by decide +kernel)
  have a928 : AllOK s928 := cons_ok 36863 s927 a927 (by decide +kernel)
  have a929 : AllOK s929 := cons_ok 36767 s928 a928 (by decide +kernel)
  have a930 : AllOK s930 := cons_ok 36711 s929 a929 (by decide +kernel)
  have a931 : AllOK s931 := cons_ok 36699 s930 a930 (by decide +kernel)
  have a932 : AllOK s932 := cons_ok 36607 s931 a931 (by decide +kernel)
  have a933 : AllOK s933 := cons_ok 36591 s932 a932 (by decide +kernel)
  have a934 : AllOK s934 := cons_ok 36583 s933 a933 (by decide +kernel)
  have a935 : AllOK s935 := cons_ok 36559 s934 a934 (by decide +kernel)
  have a936 : AllOK s936 := cons_ok 36507 s935 a935 (by decide +kernel)
  have a937 : AllOK s937 := cons_ok 36479 s936 a936 (by decide +kernel)
  have a938 : AllOK s938 := cons_ok 36463 s937 a937 (by decide +kernel)
  have a939 : AllOK s939 := cons_ok 36399 s938 a938 (by decide +kernel)
  have a940 : AllOK s940 := cons_ok 36351 s939 a939 (by decide +kernel)
  have a941 : AllOK s941 := cons_ok 36335 s940 a940 (by decide +kernel)
  have a942 : AllOK s942 := cons_ok 36303 s941 a941 (by decide +kernel)
  have a943 : AllOK s943 := cons_ok 36287 s942 a942 (by decide +kernel)
  have a944 : AllOK s944 := cons_ok 36255 s943 a943 (by decide +kernel)
  have a945 : AllOK s945 := cons_ok 36199 s944 a944 (by decide +kernel)
  have a946 : AllOK s946 := cons_ok 36167 s945 a945 (by decide +kernel)
  have a947 : AllOK s947 := cons_ok 36123 s946 a946 (by decide +kernel)
  have a948 : AllOK s948 := cons_ok 36095 s947 a947 (by decide +kernel)
  have a949 : AllOK s949 := cons_ok 36091 s948 a948 (by decide +kernel)
  have a950 : AllOK s950 := cons_ok 36079 s949 a949 (by decide +kernel)
  have a951 : AllOK s951 := cons_ok 36047 s950 a950 (by decide +kernel)
  have a952 : AllOK s952 := cons_ok 36031 s951 a951 (by decide +kernel)
  have a953 : AllOK s953 := cons_ok 36007 s952 a952 (by decide +kernel)
  have a954 : AllOK s954 := cons_ok 35999 s953 a953 (by decide +kernel)
  have a955 : AllOK s955 := cons_ok 35995 s954 a954 (by decide +kernel)
  have a956 : AllOK s956 := cons_ok 35967 s955 a955 (by decide +kernel)
  have a957 : AllOK s957 := cons_ok 35951 s956 a956 (by decide +kernel)
  have a958 : AllOK s958 := cons_ok 35943 s957 a957 (by decide +kernel)
  have a959 : AllOK s959 := cons_ok 35871 s958 a958 (by decide +kernel)
  have a960 : AllOK s960 := cons_ok 35867 s959 a959 (by decide +kernel)
  have a961 : AllOK s961 := cons_ok 35839 s960 a960 (by decide +kernel)
  have a962 : AllOK s962 := cons_ok 35823 s961 a961 (by decide +kernel)
  have a963 : AllOK s963 := cons_ok 35775 s962 a962 (by decide +kernel)
  have a964 : AllOK s964 := cons_ok 35711 s963 a963 (by decide +kernel)
  have a965 : AllOK s965 := cons_ok 35695 s964 a964 (by decide +kernel)
  have a966 : AllOK s966 := cons_ok 35687 s965 a965 (by decide +kernel)
  have a967 : AllOK s967 := cons_ok 35655 s966 a966 (by decide +kernel)
  have a968 : AllOK s968 := cons_ok 35647 s967 a967 (by decide +kernel)
  have a969 : AllOK s969 := cons_ok 35611 s968 a968 (by decide +kernel)
  have a970 : AllOK s970 := cons_ok 35559 s969 a969 (by decide +kernel)
  have a971 : AllOK s971 := cons_ok 35519 s970 a970 (by decide +kernel)
  have a972 : AllOK s972 := cons_ok 35483 s971 a971 (by decide +kernel)
  have a973 : AllOK s973 := cons_ok 35455 s972 a972 (by decide +kernel)
  have a974 : AllOK s974 := cons_ok 35439 s973 a973 (by decide +kernel)
  have a975 : AllOK s975 := cons_ok 35327 s974 a974 (by decide +kernel)
  have a976 : AllOK s976 := cons_ok 35303 s975 a975 (by decide +kernel)
  have a977 : AllOK s977 := cons_ok 35295 s976 a976 (by decide +kernel)
  have a978 : AllOK s978 := cons_ok 35263 s977 a977 (by decide +kernel)
  have a979 : AllOK s979 := cons_ok 35227 s978 a978 (by decide +kernel)
  have a980 : AllOK s980 := cons_ok 35175 s979 a979 (by decide +kernel)
  have a981 : AllOK s981 := cons_ok 35143 s980 a980 (by decide +kernel)
  have a982 : AllOK s982 := cons_ok 35135 s981 a981 (by decide +kernel)
  have a983 : AllOK s983 := cons_ok 35055 s982 a982 (by decide +kernel)
  have a984 : AllOK s984 := cons_ok 34983 s983 a983 (by decide +kernel)
  have a985 : AllOK s985 := cons_ok 34975 s984 a984 (by decide +kernel)
  have a986 : AllOK s986 := cons_ok 34943 s985 a985 (by decide +kernel)
  have a987 : AllOK s987 := cons_ok 34919 s986 a986 (by decide +kernel)
  have a988 : AllOK s988 := cons_ok 34907 s987 a987 (by decide +kernel)
  have a989 : AllOK s989 := cons_ok 34879 s988 a988 (by decide +kernel)
  have a990 : AllOK s990 := cons_ok 34815 s989 a989 (by decide +kernel)
  have a991 : AllOK s991 := cons_ok 34811 s990 a990 (by decide +kernel)
  have a992 : AllOK s992 := cons_ok 34727 s991 a991 (by decide +kernel)
  have a993 : AllOK s993 := cons_ok 34719 s992 a992 (by decide +kernel)
  have a994 : AllOK s994 := cons_ok 34687 s993 a993 (by decide +kernel)
  have a995 : AllOK s995 := cons_ok 34663 s994 a994 (by decide +kernel)
  have a996 : AllOK s996 := cons_ok 34587 s995 a995 (by decide +kernel)
  have a997 : AllOK s997 := cons_ok 34559 s996 a996 (by decide +kernel)
  have a998 : AllOK s998 := cons_ok 34511 s997 a997 (by decide +kernel)
  have a999 : AllOK s999 := cons_ok 34463 s998 a998 (by decide +kernel)
  have a1000 : AllOK s1000 := cons_ok 34459 s999 a999 (by decide +kernel)
  have a1001 : AllOK s1001 := cons_ok 34431 s1000 a1000 (by decide +kernel)
  have a1002 : AllOK s1002 := cons_ok 34407 s1001 a1001 (by decide +kernel)
  have a1003 : AllOK s1003 := cons_ok 34395 s1002 a1002 (by decide +kernel)
  have a1004 : AllOK s1004 := cons_ok 34351 s1003 a1003 (by decide +kernel)
  have a1005 : AllOK s1005 := cons_ok 34303 s1004 a1004 (by decide +kernel)
  have a1006 : AllOK s1006 := cons_ok 34287 s1005 a1005 (by decide +kernel)
  have a1007 : AllOK s1007 := cons_ok 34279 s1006 a1006 (by decide +kernel)
  have a1008 : AllOK s1008 := cons_ok 34239 s1007 a1007 (by decide +kernel)
  have a1009 : AllOK s1009 := cons_ok 34207 s1008 a1008 (by decide +kernel)
  have a1010 : AllOK s1010 := cons_ok 34175 s1009 a1009 (by decide +kernel)
  have a1011 : AllOK s1011 := cons_ok 34119 s1010 a1010 (by decide +kernel)
  have a1012 : AllOK s1012 := cons_ok 34075 s1011 a1011 (by decide +kernel)
  have a1013 : AllOK s1013 := cons_ok 34047 s1012 a1012 (by decide +kernel)
  have a1014 : AllOK s1014 := cons_ok 34031 s1013 a1013 (by decide +kernel)
  have a1015 : AllOK s1015 := cons_ok 34023 s1014 a1014 (by decide +kernel)
  have a1016 : AllOK s1016 := cons_ok 33951 s1015 a1015 (by decide +kernel)
  have a1017 : AllOK s1017 := cons_ok 33947 s1016 a1016 (by decide +kernel)
  have a1018 : AllOK s1018 := cons_ok 33895 s1017 a1017 (by decide +kernel)
  have a1019 : AllOK s1019 := cons_ok 33883 s1018 a1018 (by decide +kernel)
  have a1020 : AllOK s1020 := cons_ok 33823 s1019 a1019 (by decide +kernel)
  have a1021 : AllOK s1021 := cons_ok 33819 s1020 a1020 (by decide +kernel)
  have a1022 : AllOK s1022 := cons_ok 33791 s1021 a1021 (by decide +kernel)
  have a1023 : AllOK s1023 := cons_ok 33775 s1022 a1022 (by decide +kernel)
  have a1024 : AllOK s1024 := cons_ok 33759 s1023 a1023 (by decide +kernel)
  have a1025 : AllOK s1025 := cons_ok 33727 s1024 a1024 (by decide +kernel)
  have a1026 : AllOK s1026 := cons_ok 33695 s1025 a1025 (by decide +kernel)
  have a1027 : AllOK s1027 := cons_ok 33639 s1026 a1026 (by decide +kernel)
  have a1028 : AllOK s1028 := cons_ok 33627 s1027 a1027 (by decide +kernel)
  have a1029 : AllOK s1029 := cons_ok 33563 s1028 a1028 (by decide +kernel)
  have a1030 : AllOK s1030 := cons_ok 33535 s1029 a1029 (by decide +kernel)
  have a1031 : AllOK s1031 := cons_ok 33519 s1030 a1030 (by decide +kernel)
  have a1032 : AllOK s1032 := cons_ok 33511 s1031 a1031 (by decide +kernel)
  have a1033 : AllOK s1033 := cons_ok 33471 s1032 a1032 (by decide +kernel)
  have a1034 : AllOK s1034 := cons_ok 33439 s1033 a1033 (by decide +kernel)
  have a1035 : AllOK s1035 := cons_ok 33435 s1034 a1034 (by decide +kernel)
  have a1036 : AllOK s1036 := cons_ok 33407 s1035 a1035 (by decide +kernel)
  have a1037 : AllOK s1037 := cons_ok 33371 s1036 a1036 (by decide +kernel)
  have a1038 : AllOK s1038 := cons_ok 33327 s1037 a1037 (by decide +kernel)
  have a1039 : AllOK s1039 := cons_ok 33279 s1038 a1038 (by decide +kernel)
  have a1040 : AllOK s1040 := cons_ok 33263 s1039 a1039 (by decide +kernel)
  have a1041 : AllOK s1041 := cons_ok 33247 s1040 a1040 (by decide +kernel)
  have a1042 : AllOK s1042 := cons_ok 33215 s1041 a1041 (by decide +kernel)
  have a1043 : AllOK s1043 := cons_ok 33127 s1042 a1042 (by decide +kernel)
  have a1044 : AllOK s1044 := cons_ok 33095 s1043 a1043 (by decide +kernel)
  have a1045 : AllOK s1045 := cons_ok 33051 s1044 a1044 (by decide +kernel)
  have a1046 : AllOK s1046 := cons_ok 33019 s1045 a1045 (by decide +kernel)
  have a1047 : AllOK s1047 := cons_ok 32991 s1046 a1046 (by decide +kernel)
  have a1048 : AllOK s1048 := cons_ok 32935 s1047 a1047 (by decide +kernel)
  have a1049 : AllOK s1049 := cons_ok 32927 s1048 a1048 (by decide +kernel)
  have a1050 : AllOK s1050 := cons_ok 32879 s1049 a1049 (by decide +kernel)
  have a1051 : AllOK s1051 := cons_ok 32871 s1050 a1050 (by decide +kernel)
  have a1052 : AllOK s1052 := cons_ok 32839 s1051 a1051 (by decide +kernel)
  have a1053 : AllOK s1053 := cons_ok 32831 s1052 a1052 (by decide +kernel)
  have a1054 : AllOK s1054 := cons_ok 32815 s1053 a1053 (by decide +kernel)
  have a1055 : AllOK s1055 := cons_ok 32799 s1054 a1054 (by decide +kernel)
  have a1056 : AllOK s1056 := cons_ok 32795 s1055 a1055 (by decide +kernel)
  exact a1056

set_option maxRecDepth 100000 in
theorem blk3 : AllOK s1321 := by
  have a1056 : AllOK s1056 := blk4
  have a1057 : AllOK s1057 := cons_ok 32767 s1056 a1056 (by decide +kernel)
  have a1058 : AllOK s1058 := cons_ok 32751 s1057 a1057 (by decide +kernel)
  have a1059 : AllOK s1059 := cons_ok 32671 s1058 a1058 (by decide +kernel)
  have a1060 : AllOK s1060 := cons_ok 32639 s1059 a1059 (by decide +kernel)
  have a1061 : AllOK s1061 := cons_ok 32615 s1060 a1060 (by decide +kernel)
  have a1062 : AllOK s1062 := cons_ok 32539 s1061 a1061 (by decide +kernel)
  have a1063 : AllOK s1063 := cons_ok 32511 s1062 a1062 (by decide +kernel)
  have a1064 : AllOK s1064 := cons_ok 32507 s1063 a1063 (by decide +kernel)
  have a1065 : AllOK s1065 := cons_ok 32495 s1064 a1064 (by decide +kernel)
  have a1066 : AllOK s1066 := cons_ok 32463 s1065 a1065 (by decide +kernel)
  have a1067 : AllOK s1067 := cons_ok 32447 s1066 a1066 (by decide +kernel)
  have a1068 : AllOK s1068 := cons_ok 32415 s1067 a1067 (by decide +kernel)
  have a1069 : AllOK s1069 := cons_ok 32411 s1068 a1068 (by decide +kernel)
  have a1070 : AllOK s1070 := cons_ok 32383 s1069 a1069 (by decide +kernel)
  have a1071 : AllOK s1071 := cons_ok 32359 s1070 a1070 (by decide +kernel)
  have a1072 : AllOK s1072 := cons_ok 32287 s1071 a1071 (by decide +kernel)
  have a1073 : AllOK s1073 := cons_ok 32255 s1072 a1072 (by decide +kernel)
  have a1074 : AllOK s1074 := cons_ok 32191 s1073 a1073 (by decide +kernel)
  have a1075 : AllOK s1075 := cons_ok 32159 s1074 a1074 (by decide +kernel)
  have a1076 : AllOK s1076 := cons_ok 32127 s1075 a1075 (by decide +kernel)
  have a1077 : AllOK s1077 := cons_ok 32103 s1076 a1076 (by decide +kernel)
  have a1078 : AllOK s1078 := cons_ok 32063 s1077 a1077 (by decide +kernel)
  have a1079 : AllOK s1079 := cons_ok 32047 s1078 a1078 (by decide +kernel)
  have a1080 : AllOK s1080 := cons_ok 32027 s1079 a1079 (by decide +kernel)
  have a1081 : AllOK s1081 := cons_ok 31999 s1080 a1080 (by decide +kernel)
  have a1082 : AllOK s1082 := cons_ok 31995 s1081 a1081 (by decide +kernel)
  have a1083 : AllOK s1083 := cons_ok 31983 s1082 a1082 (by decide +kernel)
  have a1084 : AllOK s1084 := cons_ok 31935 s1083 a1083 (by decide +kernel)
  have a1085 : AllOK s1085 := cons_ok 31911 s1084 a1084 (by decide +kernel)
  have a1086 : AllOK s1086 := cons_ok 31903 s1085 a1085 (by decide +kernel)
  have a1087 : AllOK s1087 := cons_ok 31871 s1086 a1086 (by decide +kernel)
  have a1088 : AllOK s1088 := cons_ok 31855 s1087 a1087 (by decide +kernel)
  have a1089 : AllOK s1089 := cons_ok 31847 s1088 a1088 (by decide +kernel)
  have a1090 : AllOK s1090 := cons_ok 31807 s1089 a1089 (by decide +kernel)
  have a1091 : AllOK s1091 := cons_ok 31743 s1090 a1090 (by decide +kernel)
  have a1092 : AllOK s1092 := cons_ok 31739 s1091 a1091 (by decide +kernel)
  have a1093 : AllOK s1093 := cons_ok 31679 s1092 a1092 (by decide +kernel)
  have a1094 : AllOK s1094 := cons_ok 31615 s1093 a1093 (by decide +kernel)
  have a1095 : AllOK s1095 := cons_ok 31591 s1094 a1094 (by decide +kernel)
  have a1096 : AllOK s1096 := cons_ok 31551 s1095 a1095 (by decide +kernel)
  have a1097 : AllOK s1097 := cons_ok 31519 s1096 a1096 (by decide +kernel)
  have a1098 : AllOK s1098 := cons_ok 31515 s1097 a1097 (by decide +kernel)
  have a1099 : AllOK s1099 := cons_ok 31487 s1098 a1098 (by decide +kernel)
  have a1100 : AllOK s1100 := cons_ok 31483 s1099 a1099 (by decide +kernel)
  have a1101 : AllOK s1101 := cons_ok 31463 s1100 a1100 (by decide +kernel)
  have a1102 : AllOK s1102 := cons_ok 31439 s1101 a1101 (by decide +kernel)
  have a1103 : AllOK s1103 := cons_ok 31423 s1102 a1102 (by decide +kernel)
  have a1104 : AllOK s1104 := cons_ok 31399 s1103 a1103 (by decide +kernel)
  have a1105 : AllOK s1105 := cons_ok 31387 s1104 a1104 (by decide +kernel)
  have a1106 : AllOK s1106 := cons_ok 31343 s1105 a1105 (by decide +kernel)
  have a1107 : AllOK s1107 := cons_ok 31279 s1106 a1106 (by decide +kernel)
  have a1108 : AllOK s1108 := cons_ok 31231 s1107 a1107 (by decide +kernel)
  have a1109 : AllOK s1109 := cons_ok 31215 s1108 a1108 (by decide +kernel)
  have a1110 : AllOK s1110 := cons_ok 31167 s1109 a1109 (by decide +kernel)
  have a1111 : AllOK s1111 := cons_ok 31131 s1110 a1110 (by decide +kernel)
  have a1112 : AllOK s1112 := cons_ok 31103 s1111 a1111 (by decide +kernel)
  have a1113 : AllOK s1113 := cons_ok 31047 s1112 a1112 (by decide +kernel)
  have a1114 : AllOK s1114 := cons_ok 31039 s1113 a1113 (by decide +kernel)
  have a1115 : AllOK s1115 := cons_ok 31003 s1114 a1114 (by decide +kernel)
  have a1116 : AllOK s1116 := cons_ok 30959 s1115 a1115 (by decide +kernel)
  have a1117 : AllOK s1117 := cons_ok 30943 s1116 a1116 (by decide +kernel)
  have a1118 : AllOK s1118 := cons_ok 30927 s1117 a1117 (by decide +kernel)
  have a1119 : AllOK s1119 := cons_ok 30879 s1118 a1118 (by decide +kernel)
  have a1120 : AllOK s1120 := cons_ok 30847 s1119 a1119 (by decide +kernel)
  have a1121 : AllOK s1121 := cons_ok 30831 s1120 a1120 (by decide +kernel)
  have a1122 : AllOK s1122 := cons_ok 30823 s1121 a1121 (by decide +kernel)
  have a1123 : AllOK s1123 := cons_ok 30811 s1122 a1122 (by decide +kernel)
  have a1124 : AllOK s1124 := cons_ok 30783 s1123 a1123 (by decide +kernel)
  have a1125 : AllOK s1125 := cons_ok 30751 s1124 a1124 (by decide +kernel)
  have a1126 : AllOK s1126 := cons_ok 30719 s1125 a1125 (by decide +kernel)
  have a1127 : AllOK s1127 := cons_ok 30631 s1126 a1126 (by decide +kernel)
  have a1128 : AllOK s1128 := cons_ok 30567 s1127 a1127 (by decide +kernel)
  have a1129 : AllOK s1129 := cons_ok 30491 s1128 a1128 (by decide +kernel)
  have a1130 : AllOK s1130 := cons_ok 30463 s1129 a1129 (by decide +kernel)
  have a1131 : AllOK s1131 := cons_ok 30439 s1130 a1130 (by decide +kernel)
  have a1132 : AllOK s1132 := cons_ok 30399 s1131 a1131 (by decide +kernel)
  have a1133 : AllOK s1133 := cons_ok 30367 s1132 a1132 (by decide +kernel)
  have a1134 : AllOK s1134 := cons_ok 30335 s1133 a1133 (by decide +kernel)
  have a1135 : AllOK s1135 := cons_ok 30255 s1134 a1134 (by decide +kernel)
  have a1136 : AllOK s1136 := cons_ok 30239 s1135 a1135 (by decide +kernel)
  have a1137 : AllOK s1137 := cons_ok 30175 s1136 a1136 (by decide +kernel)
  have a1138 : AllOK s1138 := cons_ok 30159 s1137 a1137 (by decide +kernel)
  have a1139 : AllOK s1139 := cons_ok 30143 s1138 a1138 (by decide +kernel)
  have a1140 : AllOK s1140 := cons_ok 30111 s1139 a1139 (by decide +kernel)
  have a1141 : AllOK s1141 := cons_ok 30055 s1140 a1140 (by decide +kernel)
  have a1142 : AllOK s1142 := cons_ok 30023 s1141 a1141 (by decide +kernel)
  have a1143 : AllOK s1143 := cons_ok 29999 s1142 a1142 (by decide +kernel)
  have a1144 : AllOK s1144 := cons_ok 29979 s1143 a1143 (by decide +kernel)
  have a1145 : AllOK s1145 := cons_ok 29951 s1144 a1144 (by decide +kernel)
  have a1146 : AllOK s1146 := cons_ok 29935 s1145 a1145 (by decide +kernel)
  have a1147 : AllOK s1147 := cons_ok 29927 s1146 a1146 (by decide +kernel)
  have a1148 : AllOK s1148 := cons_ok 29919 s1147 a1147 (by decide +kernel)
  have a1149 : AllOK s1149 := cons_ok 29855 s1148 a1148 (by decide +kernel)
  have a1150 : AllOK s1150 := cons_ok 29799 s1149 a1149 (by decide +kernel)
  have a1151 : AllOK s1151 := cons_ok 29787 s1150 a1150 (by decide +kernel)
  have a1152 : AllOK s1152 := cons_ok 29727 s1151 a1151 (by decide +kernel)
  have a1153 : AllOK s1153 := cons_ok 29723 s1152 a1152 (by decide +kernel)
  have a1154 : AllOK s1154 := cons_ok 29695 s1153 a1153 (by decide +kernel)
  have a1155 : AllOK s1155 := cons_ok 29663 s1154 a1154 (by decide +kernel)
  have a1156 : AllOK s1156 := cons_ok 29567 s1155 a1155 (by decide +kernel)
  have a1157 : AllOK s1157 := cons_ok 29543 s1156 a1156 (by decide +kernel)
  have a1158 : AllOK s1158 := cons_ok 29511 s1157 a1157 (by decide +kernel)
  have a1159 : AllOK s1159 := cons_ok 29471 s1158 a1158 (by decide +kernel)
  have a1160 : AllOK s1160 := cons_ok 29439 s1159 a1159 (by decide +kernel)
  have a1161 : AllOK s1161 := cons_ok 29423 s1160 a1160 (by decide +kernel)
  have a1162 : AllOK s1162 := cons_ok 29415 s1161 a1161 (by decide +kernel)
  have a1163 : AllOK s1163 := cons_ok 29391 s1162 a1162 (by decide +kernel)
  have a1164 : AllOK s1164 := cons_ok 29375 s1163 a1163 (by decide +kernel)
  have a1165 : AllOK s1165 := cons_ok 29351 s1164 a1164 (by decide +kernel)
  have a1166 : AllOK s1166 := cons_ok 29343 s1165 a1165 (by decide +kernel)
  have a1167 : AllOK s1167 := cons_ok 29339 s1166 a1166 (by decide +kernel)
  have a1168 : AllOK s1168 := cons_ok 29311 s1167 a1167 (by decide +kernel)
  have a1169 : AllOK s1169 := cons_ok 29295 s1168 a1168 (by decide +kernel)
  have a1170 : AllOK s1170 := cons_ok 29275 s1169 a1169 (by decide +kernel)
  have a1171 : AllOK s1171 := cons_ok 29215 s1170 a1170 (by decide +kernel)
  have a1172 : AllOK s1172 := cons_ok 29211 s1171 a1171 (by decide +kernel)
  have a1173 : AllOK s1173 := cons_ok 29183 s1172 a1172 (by decide +kernel)
  have a1174 : AllOK s1174 := cons_ok 29167 s1173 a1173 (by decide +kernel)
  have a1175 : AllOK s1175 := cons_ok 29159 s1174 a1174 (by decide +kernel)
  have a1176 : AllOK s1176 := cons_ok 29151 s1175 a1175 (by decide +kernel)
  have a1177 : AllOK s1177 := cons_ok 29119 s1176 a1176 (by decide +kernel)
  have a1178 : AllOK s1178 := cons_ok 28991 s1177 a1177 (by decide +kernel)
  have a1179 : AllOK s1179 := cons_ok 28975 s1178 a1178 (by decide +kernel)
  have a1180 : AllOK s1180 := cons_ok 28955 s1179 a1179 (by decide +kernel)
  have a1181 : AllOK s1181 := cons_ok 28923 s1180 a1180 (by decide +kernel)
  have a1182 : AllOK s1182 := cons_ok 28911 s1181 a1181 (by decide +kernel)
  have a1183 : AllOK s1183 := cons_ok 28895 s1182 a1182 (by decide +kernel)
  have a1184 : AllOK s1184 := cons_ok 28863 s1183 a1183 (by decide +kernel)
  have a1185 : AllOK s1185 := cons_ok 28839 s1184 a1184 (by decide +kernel)
  have a1186 : AllOK s1186 := cons_ok 28831 s1185 a1185 (by decide +kernel)
  have a1187 : AllOK s1187 := cons_ok 28783 s1186 a1186 (by decide +kernel)
  have a1188 : AllOK s1188 := cons_ok 28763 s1187 a1187 (by decide +kernel)
  have a1189 : AllOK s1189 := cons_ok 28743 s1188 a1188 (by decide +kernel)
  have a1190 : AllOK s1190 := cons_ok 28719 s1189 a1189 (by decide +kernel)
  have a1191 : AllOK s1191 := cons_ok 28699 s1190 a1190 (by decide +kernel)
  have a1192 : AllOK s1192 := cons_ok 28671 s1191 a1191 (by decide +kernel)
  have a1193 : AllOK s1193 := cons_ok 28607 s1192 a1192 (by decide +kernel)
  have a1194 : AllOK s1194 := cons_ok 28583 s1193 a1193 (by decide +kernel)
  have a1195 : AllOK s1195 := cons_ok 28575 s1194 a1194 (by decide +kernel)
  have a1196 : AllOK s1196 := cons_ok 28519 s1195 a1195 (by decide +kernel)
  have a1197 : AllOK s1197 := cons_ok 28443 s1196 a1196 (by decide +kernel)
  have a1198 : AllOK s1198 := cons_ok 28415 s1197 a1197 (by decide +kernel)
  have a1199 : AllOK s1199 := cons_ok 28399 s1198 a1198 (by decide +kernel)
  have a1200 : AllOK s1200 := cons_ok 28391 s1199 a1199 (by decide +kernel)
  have a1201 : AllOK s1201 := cons_ok 28367 s1200 a1200 (by decide +kernel)
  have a1202 : AllOK s1202 := cons_ok 28315 s1201 a1201 (by decide +kernel)
  have a1203 : AllOK s1203 := cons_ok 28287 s1202 a1202 (by decide +kernel)
  have a1204 : AllOK s1204 := cons_ok 28271 s1203 a1203 (by decide +kernel)
  have a1205 : AllOK s1205 := cons_ok 28207 s1204 a1204 (by decide +kernel)
  have a1206 : AllOK s1206 := cons_ok 28187 s1205 a1205 (by decide +kernel)
  have a1207 : AllOK s1207 := cons_ok 28159 s1206 a1206 (by decide +kernel)
  have a1208 : AllOK s1208 := cons_ok 28143 s1207 a1207 (by decide +kernel)
  have a1209 : AllOK s1209 := cons_ok 28111 s1208 a1208 (by decide +kernel)
  have a1210 : AllOK s1210 := cons_ok 28063 s1209 a1209 (by decide +kernel)
  have a1211 : AllOK s1211 := cons_ok 28007 s1210 a1210 (by decide +kernel)
  have a1212 : AllOK s1212 := cons_ok 27967 s1211 a1211 (by decide +kernel)
  have a1213 : AllOK s1213 := cons_ok 27931 s1212 a1212 (by decide +kernel)
  have a1214 : AllOK s1214 := cons_ok 27899 s1213 a1213 (by decide +kernel)
  have a1215 : AllOK s1215 := cons_ok 27887 s1214 a1214 (by decide +kernel)
  have a1216 : AllOK s1216 := cons_ok 27815 s1215 a1215 (by decide +kernel)
  have a1217 : AllOK s1217 := cons_ok 27807 s1216 a1216 (by decide +kernel)
  have a1218 : AllOK s1218 := cons_ok 27803 s1217 a1217 (by decide +kernel)
  have a1219 : AllOK s1219 := cons_ok 27775 s1218 a1218 (by decide +kernel)
  have a1220 : AllOK s1220 := cons_ok 27751 s1219 a1219 (by decide +kernel)
  have a1221 : AllOK s1221 := cons_ok 27679 s1220 a1220 (by decide +kernel)
  have a1222 : AllOK s1222 := cons_ok 27647 s1221 a1221 (by decide +kernel)
  have a1223 : AllOK s1223 := cons_ok 27631 s1222 a1222 (by decide +kernel)
  have a1224 : AllOK s1224 := cons_ok 27583 s1223 a1223 (by decide +kernel)
  have a1225 : AllOK s1225 := cons_ok 27519 s1224 a1224 (by decide +kernel)
  have a1226 : AllOK s1226 := cons_ok 27503 s1225 a1225 (by decide +kernel)
  have a1227 : AllOK s1227 := cons_ok 27495 s1226 a1226 (by decide +kernel)
  have a1228 : AllOK s1228 := cons_ok 27463 s1227 a1227 (by decide +kernel)
  have a1229 : AllOK s1229 := cons_ok 27455 s1228 a1228 (by decide +kernel)
  have a1230 : AllOK s1230 := cons_ok 27419 s1229 a1229 (by decide +kernel)
  have a1231 : AllOK s1231 := cons_ok 27391 s1230 a1230 (by decide +kernel)
  have a1232 : AllOK s1232 := cons_ok 27387 s1231 a1231 (by decide +kernel)
  have a1233 : AllOK s1233 := cons_ok 27375 s1232 a1232 (by decide +kernel)
  have a1234 : AllOK s1234 := cons_ok 27367 s1233 a1233 (by decide +kernel)
  have a1235 : AllOK s1235 := cons_ok 27327 s1234 a1234 (by decide +kernel)
  have a1236 : AllOK s1236 := cons_ok 27295 s1235 a1235 (by decide +kernel)
  have a1237 : AllOK s1237 := cons_ok 27263 s1236 a1236 (by decide +kernel)
  have a1238 : AllOK s1238 := cons_ok 27247 s1237 a1237 (by decide +kernel)
  have a1239 : AllOK s1239 := cons_ok 27227 s1238 a1238 (by decide +kernel)
  have a1240 : AllOK s1240 := cons_ok 27135 s1239 a1239 (by decide +kernel)
  have a1241 : AllOK s1241 := cons_ok 27103 s1240 a1240 (by decide +kernel)
  have a1242 : AllOK s1242 := cons_ok 27087 s1241 a1241 (by decide +kernel)
  have a1243 : AllOK s1243 := cons_ok 27071 s1242 a1242 (by decide +kernel)
  have a1244 : AllOK s1244 := cons_ok 27035 s1243 a1243 (by decide +kernel)
  have a1245 : AllOK s1245 := cons_ok 26983 s1244 a1244 (by decide +kernel)
  have a1246 : AllOK s1246 := cons_ok 26951 s1245 a1245 (by decide +kernel)
  have a1247 : AllOK s1247 := cons_ok 26943 s1246 a1246 (by decide +kernel)
  have a1248 : AllOK s1248 := cons_ok 26879 s1247 a1247 (by decide +kernel)
  have a1249 : AllOK s1249 := cons_ok 26875 s1248 a1248 (by decide +kernel)
  have a1250 : AllOK s1250 := cons_ok 26863 s1249 a1249 (by decide +kernel)
  have a1251 : AllOK s1251 := cons_ok 26855 s1250 a1250 (by decide +kernel)
  have a1252 : AllOK s1252 := cons_ok 26831 s1251 a1251 (by decide +kernel)
  have a1253 : AllOK s1253 := cons_ok 26791 s1252 a1252 (by decide +kernel)
  have a1254 : AllOK s1254 := cons_ok 26783 s1253 a1253 (by decide +kernel)
  have a1255 : AllOK s1255 := cons_ok 26751 s1254 a1254 (by decide +kernel)
  have a1256 : AllOK s1256 := cons_ok 26735 s1255 a1255 (by decide +kernel)
  have a1257 : AllOK s1257 := cons_ok 26727 s1256 a1256 (by decide +kernel)
  have a1258 : AllOK s1258 := cons_ok 26715 s1257 a1257 (by decide +kernel)
  have a1259 : AllOK s1259 := cons_ok 26695 s1258 a1258 (by decide +kernel)
  have a1260 : AllOK s1260 := cons_ok 26687 s1259 a1259 (by decide +kernel)
  have a1261 : AllOK s1261 := cons_ok 26623 s1260 a1260 (by decide +kernel)
  have a1262 : AllOK s1262 := cons_ok 26495 s1261 a1261 (by decide +kernel)
  have a1263 : AllOK s1263 := cons_ok 26479 s1262 a1262 (by decide +kernel)
  have a1264 : AllOK s1264 := cons_ok 26471 s1263 a1263 (by decide +kernel)
  have a1265 : AllOK s1265 := cons_ok 26395 s1264 a1264 (by decide +kernel)
  have a1266 : AllOK s1266 := cons_ok 26319 s1265 a1265 (by decide +kernel)
  have a1267 : AllOK s1267 := cons_ok 26271 s1266 a1266 (by decide +kernel)
  have a1268 : AllOK s1268 := cons_ok 26239 s1267 a1267 (by decide +kernel)
  have a1269 : AllOK s1269 := cons_ok 26215 s1268 a1268 (by decide +kernel)
  have a1270 : AllOK s1270 := cons_ok 26203 s1269 a1269 (by decide +kernel)
  have a1271 : AllOK s1271 := cons_ok 26159 s1270 a1270 (by decide +kernel)
  have a1272 : AllOK s1272 := cons_ok 26111 s1271 a1271 (by decide +kernel)
  have a1273 : AllOK s1273 := cons_ok 26095 s1272 a1272 (by decide +kernel)
  have a1274 : AllOK s1274 := cons_ok 26079 s1273 a1273 (by decide +kernel)
  have a1275 : AllOK s1275 := cons_ok 26047 s1274 a1274 (by decide +kernel)
  have a1276 : AllOK s1276 := cons_ok 25983 s1275 a1275 (by decide +kernel)
  have a1277 : AllOK s1277 := cons_ok 25959 s1276 a1276 (by decide +kernel)
  have a1278 : AllOK s1278 := cons_ok 25927 s1277 a1277 (by decide +kernel)
  have a1279 : AllOK s1279 := cons_ok 25919 s1278 a1278 (by decide +kernel)
  have a1280 : AllOK s1280 := cons_ok 25883 s1279 a1279 (by decide +kernel)
  have a1281 : AllOK s1281 := cons_ok 25855 s1280 a1280 (by decide +kernel)
  have a1282 : AllOK s1282 := cons_ok 25839 s1281 a1281 (by decide +kernel)
  have a1283 : AllOK s1283 := cons_ok 25759 s1282 a1282 (by decide +kernel)
  have a1284 : AllOK s1284 := cons_ok 25755 s1283 a1283 (by decide +kernel)
  have a1285 : AllOK s1285 := cons_ok 25727 s1284 a1284 (by decide +kernel)
  have a1286 : AllOK s1286 := cons_ok 25631 s1285 a1285 (by decide +kernel)
  have a1287 : AllOK s1287 := cons_ok 25627 s1286 a1286 (by decide +kernel)
  have a1288 : AllOK s1288 := cons_ok 25567 s1287 a1287 (by decide +kernel)
  have a1289 : AllOK s1289 := cons_ok 25535 s1288 a1288 (by decide +kernel)
  have a1290 : AllOK s1290 := cons_ok 25447 s1289 a1289 (by decide +kernel)
  have a1291 : AllOK s1291 := cons_ok 25435 s1290 a1290 (by decide +kernel)
  have a1292 : AllOK s1292 := cons_ok 25407 s1291 a1291 (by decide +kernel)
  have a1293 : AllOK s1293 := cons_ok 25343 s1292 a1292 (by decide +kernel)
  have a1294 : AllOK s1294 := cons_ok 25339 s1293 a1293 (by decide +kernel)
  have a1295 : AllOK s1295 := cons_ok 25327 s1294 a1294 (by decide +kernel)
  have a1296 : AllOK s1296 := cons_ok 25319 s1295 a1295 (by decide +kernel)
  have a1297 : AllOK s1297 := cons_ok 25279 s1296 a1296 (by decide +kernel)
  have a1298 : AllOK s1298 := cons_ok 25243 s1297 a1297 (by decide +kernel)
  have a1299 : AllOK s1299 := cons_ok 25215 s1298 a1298 (by decide +kernel)
  have a1300 : AllOK s1300 := cons_ok 25179 s1299 a1299 (by decide +kernel)
  have a1301 : AllOK s1301 := cons_ok 25135 s1300 a1300 (by decide +kernel)
  have a1302 : AllOK s1302 := cons_ok 25087 s1301 a1301 (by decide +kernel)
  have a1303 : AllOK s1303 := cons_ok 25071 s1302 a1302 (by decide +kernel)
  have a1304 : AllOK s1304 := cons_ok 25063 s1303 a1303 (by decide +kernel)
  have a1305 : AllOK s1305 := cons_ok 25055 s1304 a1304 (by decide +kernel)
  have a1306 : AllOK s1306 := cons_ok 25023 s1305 a1305 (by decide +kernel)
  have a1307 : AllOK s1307 := cons_ok 24991 s1306 a1306 (by decide +kernel)
  have a1308 : AllOK s1308 := cons_ok 24987 s1307 a1307 (by decide +kernel)
  have a1309 : AllOK s1309 := cons_ok 24935 s1308 a1308 (by decide +kernel)
  have a1310 : AllOK s1310 := cons_ok 24903 s1309 a1309 (by decide +kernel)
  have a1311 : AllOK s1311 := cons_ok 24895 s1310 a1310 (by decide +kernel)
  have a1312 : AllOK s1312 := cons_ok 24859 s1311 a1311 (by decide +kernel)
  have a1313 : AllOK s1313 := cons_ok 24827 s1312 a1312 (by decide +kernel)
  have a1314 : AllOK s1314 := cons_ok 24799 s1313 a1313 (by decide +kernel)
  have a1315 : AllOK s1315 := cons_ok 24743 s1314 a1314 (by decide +kernel)
  have a1316 : AllOK s1316 := cons_ok 24735 s1315 a1315 (by decide +kernel)
  have a1317 : AllOK s1317 := cons_ok 24687 s1316 a1316 (by decide +kernel)
  have a1318 : AllOK s1318 := cons_ok 24667 s1317 a1317 (by decide +kernel)
  have a1319 : AllOK s1319 := cons_ok 24623 s1318 a1318 (by decide +kernel)
  have a1320 : AllOK s1320 := cons_ok 24607 s1319 a1319 (by decide +kernel)
  have a1321 : AllOK s1321 := cons_ok 24603 s1320 a1320 (by decide +kernel)
  exact a1321

set_option maxRecDepth 100000 in
theorem blk2 : AllOK s1586 := by
  have a1321 : AllOK s1321 := blk3
  have a1322 : AllOK s1322 := cons_ok 24575 s1321 a1321 (by decide +kernel)
  have a1323 : AllOK s1323 := cons_ok 24511 s1322 a1322 (by decide +kernel)
  have a1324 : AllOK s1324 := cons_ok 24479 s1323 a1323 (by decide +kernel)
  have a1325 : AllOK s1325 := cons_ok 24447 s1324 a1324 (by decide +kernel)
  have a1326 : AllOK s1326 := cons_ok 24423 s1325 a1325 (by decide +kernel)
  have a1327 : AllOK s1327 := cons_ok 24411 s1326 a1326 (by decide +kernel)
  have a1328 : AllOK s1328 := cons_ok 24347 s1327 a1327 (by decide +kernel)
  have a1329 : AllOK s1329 := cons_ok 24319 s1328 a1328 (by decide +kernel)
  have a1330 : AllOK s1330 := cons_ok 24315 s1329 a1329 (by decide +kernel)
  have a1331 : AllOK s1331 := cons_ok 24271 s1330 a1330 (by decide +kernel)
  have a1332 : AllOK s1332 := cons_ok 24255 s1331 a1331 (by decide +kernel)
  have a1333 : AllOK s1333 := cons_ok 24223 s1332 a1332 (by decide +kernel)
  have a1334 : AllOK s1334 := cons_ok 24219 s1333 a1333 (by decide +kernel)
  have a1335 : AllOK s1335 := cons_ok 24191 s1334 a1334 (by decide +kernel)
  have a1336 : AllOK s1336 := cons_ok 24167 s1335 a1335 (by decide +kernel)
  have a1337 : AllOK s1337 := cons_ok 24111 s1336 a1336 (by decide +kernel)
  have a1338 : AllOK s1338 := cons_ok 24095 s1337 a1337 (by decide +kernel)
  have a1339 : AllOK s1339 := cons_ok 24091 s1338 a1338 (by decide +kernel)
  have a1340 : AllOK s1340 := cons_ok 24063 s1339 a1339 (by decide +kernel)
  have a1341 : AllOK s1341 := cons_ok 24031 s1340 a1340 (by decide +kernel)
  have a1342 : AllOK s1342 := cons_ok 23999 s1341 a1341 (by decide +kernel)
  have a1343 : AllOK s1343 := cons_ok 23967 s1342 a1342 (by decide +kernel)
  have a1344 : AllOK s1344 := cons_ok 23911 s1343 a1343 (by decide +kernel)
  have a1345 : AllOK s1345 := cons_ok 23871 s1344 a1344 (by decide +kernel)
  have a1346 : AllOK s1346 := cons_ok 23855 s1345 a1345 (by decide +kernel)
  have a1347 : AllOK s1347 := cons_ok 23807 s1346 a1346 (by decide +kernel)
  have a1348 : AllOK s1348 := cons_ok 23791 s1347 a1347 (by decide +kernel)
  have a1349 : AllOK s1349 := cons_ok 23719 s1348 a1348 (by decide +kernel)
  have a1350 : AllOK s1350 := cons_ok 23679 s1349 a1349 (by decide +kernel)
  have a1351 : AllOK s1351 := cons_ok 23655 s1350 a1350 (by decide +kernel)
  have a1352 : AllOK s1352 := cons_ok 23579 s1351 a1351 (by decide +kernel)
  have a1353 : AllOK s1353 := cons_ok 23551 s1352 a1352 (by decide +kernel)
  have a1354 : AllOK s1354 := cons_ok 23547 s1353 a1353 (by decide +kernel)
  have a1355 : AllOK s1355 := cons_ok 23535 s1354 a1354 (by decide +kernel)
  have a1356 : AllOK s1356 := cons_ok 23519 s1355 a1355 (by decide +kernel)
  have a1357 : AllOK s1357 := cons_ok 23487 s1356 a1356 (by decide +kernel)
  have a1358 : AllOK s1358 := cons_ok 23423 s1357 a1357 (by decide +kernel)
  have a1359 : AllOK s1359 := cons_ok 23327 s1358 a1358 (by decide +kernel)
  have a1360 : AllOK s1360 := cons_ok 23323 s1359 a1359 (by decide +kernel)
  have a1361 : AllOK s1361 := cons_ok 23295 s1360 a1360 (by decide +kernel)
  have a1362 : AllOK s1362 := cons_ok 23291 s1361 a1361 (by decide +kernel)
  have a1363 : AllOK s1363 := cons_ok 23279 s1362 a1362 (by decide +kernel)
  have a1364 : AllOK s1364 := cons_ok 23271 s1363 a1363 (by decide +kernel)
  have a1365 : AllOK s1365 := cons_ok 23247 s1364 a1364 (by decide +kernel)
  have a1366 : AllOK s1366 := cons_ok 23207 s1365 a1365 (by decide +kernel)
  have a1367 : AllOK s1367 := cons_ok 23195 s1366 a1366 (by decide +kernel)
  have a1368 : AllOK s1368 := cons_ok 23151 s1367 a1367 (by decide +kernel)
  have a1369 : AllOK s1369 := cons_ok 23087 s1368 a1368 (by decide +kernel)
  have a1370 : AllOK s1370 := cons_ok 23039 s1369 a1369 (by decide +kernel)
  have a1371 : AllOK s1371 := cons_ok 23023 s1370 a1370 (by decide +kernel)
  have a1372 : AllOK s1372 := cons_ok 23007 s1371 a1371 (by decide +kernel)
  have a1373 : AllOK s1373 := cons_ok 22975 s1372 a1372 (by decide +kernel)
  have a1374 : AllOK s1374 := cons_ok 22855 s1373 a1373 (by decide +kernel)
  have a1375 : AllOK s1375 := cons_ok 22847 s1374 a1374 (by decide +kernel)
  have a1376 : AllOK s1376 := cons_ok 22783 s1375 a1375 (by decide +kernel)
  have a1377 : AllOK s1377 := cons_ok 22779 s1376 a1376 (by decide +kernel)
  have a1378 : AllOK s1378 := cons_ok 22767 s1377 a1377 (by decide +kernel)
  have a1379 : AllOK s1379 := cons_ok 22735 s1378 a1378 (by decide +kernel)
  have a1380 : AllOK s1380 := cons_ok 22687 s1379 a1379 (by decide +kernel)
  have a1381 : AllOK s1381 := cons_ok 22639 s1380 a1380 (by decide +kernel)
  have a1382 : AllOK s1382 := cons_ok 22631 s1381 a1381 (by decide +kernel)
  have a1383 : AllOK s1383 := cons_ok 22619 s1382 a1382 (by decide +kernel)
  have a1384 : AllOK s1384 := cons_ok 22591 s1383 a1383 (by decide +kernel)
  have a1385 : AllOK s1385 := cons_ok 22559 s1384 a1384 (by decide +kernel)
  have a1386 : AllOK s1386 := cons_ok 22527 s1385 a1385 (by decide +kernel)
  have a1387 : AllOK s1387 := cons_ok 22523 s1386 a1386 (by decide +kernel)
  have a1388 : AllOK s1388 := cons_ok 22463 s1387 a1387 (by decide +kernel)
  have a1389 : AllOK s1389 := cons_ok 22439 s1388 a1388 (by decide +kernel)
  have a1390 : AllOK s1390 := cons_ok 22383 s1389 a1389 (by decide +kernel)
  have a1391 : AllOK s1391 := cons_ok 22375 s1390 a1390 (by decide +kernel)
  have a1392 : AllOK s1392 := cons_ok 22299 s1391 a1391 (by decide +kernel)
  have a1393 : AllOK s1393 := cons_ok 22271 s1392 a1392 (by decide +kernel)
  have a1394 : AllOK s1394 := cons_ok 22247 s1393 a1393 (by decide +kernel)
  have a1395 : AllOK s1395 := cons_ok 22223 s1394 a1394 (by decide +kernel)
  have a1396 : AllOK s1396 := cons_ok 22175 s1395 a1395 (by decide +kernel)
  have a1397 : AllOK s1397 := cons_ok 22143 s1396 a1396 (by decide +kernel)
  have a1398 : AllOK s1398 := cons_ok 22063 s1397 a1397 (by decide +kernel)
  have a1399 : AllOK s1399 := cons_ok 22043 s1398 a1398 (by decide +kernel)
  have a1400 : AllOK s1400 := cons_ok 21983 s1399 a1399 (by decide +kernel)
  have a1401 : AllOK s1401 := cons_ok 21967 s1400 a1400 (by decide +kernel)
  have a1402 : AllOK s1402 := cons_ok 21951 s1401 a1401 (by decide +kernel)
  have a1403 : AllOK s1403 := cons_ok 21919 s1402 a1402 (by decide +kernel)
  have a1404 : AllOK s1404 := cons_ok 21887 s1403 a1403 (by decide +kernel)
  have a1405 : AllOK s1405 := cons_ok 21863 s1404 a1404 (by decide +kernel)
  have a1406 : AllOK s1406 := cons_ok 21831 s1405 a1405 (by decide +kernel)
  have a1407 : AllOK s1407 := cons_ok 21787 s1406 a1406 (by decide +kernel)
  have a1408 : AllOK s1408 := cons_ok 21759 s1407 a1407 (by decide +kernel)
  have a1409 : AllOK s1409 := cons_ok 21743 s1408 a1408 (by decide +kernel)
  have a1410 : AllOK s1410 := cons_ok 21671 s1409 a1409 (by decide +kernel)
  have a1411 : AllOK s1411 := cons_ok 21663 s1410 a1410 (by decide +kernel)
  have a1412 : AllOK s1412 := cons_ok 21631 s1411 a1411 (by decide +kernel)
  have a1413 : AllOK s1413 := cons_ok 21607 s1412 a1412 (by decide +kernel)
  have a1414 : AllOK s1414 := cons_ok 21551 s1413 a1413 (by decide +kernel)
  have a1415 : AllOK s1415 := cons_ok 21535 s1414 a1414 (by decide +kernel)
  have a1416 : AllOK s1416 := cons_ok 21531 s1415 a1415 (by decide +kernel)
  have a1417 : AllOK s1417 := cons_ok 21503 s1416 a1416 (by decide +kernel)
  have a1418 : AllOK s1418 := cons_ok 21439 s1417 a1417 (by decide +kernel)
  have a1419 : AllOK s1419 := cons_ok 21375 s1418 a1418 (by decide +kernel)
  have a1420 : AllOK s1420 := cons_ok 21351 s1419 a1419 (by decide +kernel)
  have a1421 : AllOK s1421 := cons_ok 21319 s1420 a1420 (by decide +kernel)
  have a1422 : AllOK s1422 := cons_ok 21279 s1421 a1421 (by decide +kernel)
  have a1423 : AllOK s1423 := cons_ok 21275 s1422 a1422 (by decide +kernel)
  have a1424 : AllOK s1424 := cons_ok 21247 s1423 a1423 (by decide +kernel)
  have a1425 : AllOK s1425 := cons_ok 21231 s1424 a1424 (by decide +kernel)
  have a1426 : AllOK s1426 := cons_ok 21199 s1425 a1425 (by decide +kernel)
  have a1427 : AllOK s1427 := cons_ok 21183 s1426 a1426 (by decide +kernel)
  have a1428 : AllOK s1428 := cons_ok 21159 s1427 a1427 (by decide +kernel)
  have a1429 : AllOK s1429 := cons_ok 21151 s1428 a1428 (by decide +kernel)
  have a1430 : AllOK s1430 := cons_ok 21147 s1429 a1429 (by decide +kernel)
  have a1431 : AllOK s1431 := cons_ok 21119 s1430 a1430 (by decide +kernel)
  have a1432 : AllOK s1432 := cons_ok 21083 s1431 a1431 (by decide +kernel)
  have a1433 : AllOK s1433 := cons_ok 21019 s1432 a1432 (by decide +kernel)
  have a1434 : AllOK s1434 := cons_ok 20991 s1433 a1433 (by decide +kernel)
  have a1435 : AllOK s1435 := cons_ok 20975 s1434 a1434 (by decide +kernel)
  have a1436 : AllOK s1436 := cons_ok 20967 s1435 a1435 (by decide +kernel)
  have a1437 : AllOK s1437 := cons_ok 20959 s1436 a1436 (by decide +kernel)
  have a1438 : AllOK s1438 := cons_ok 20895 s1437 a1437 (by decide +kernel)
  have a1439 : AllOK s1439 := cons_ok 20799 s1438 a1438 (by decide +kernel)
  have a1440 : AllOK s1440 := cons_ok 20763 s1439 a1439 (by decide +kernel)
  have a1441 : AllOK s1441 := cons_ok 20735 s1440 a1440 (by decide +kernel)
  have a1442 : AllOK s1442 := cons_ok 20731 s1441 a1441 (by decide +kernel)
  have a1443 : AllOK s1443 := cons_ok 20719 s1442 a1442 (by decide +kernel)
  have a1444 : AllOK s1444 := cons_ok 20703 s1443 a1443 (by decide +kernel)
  have a1445 : AllOK s1445 := cons_ok 20671 s1444 a1444 (by decide +kernel)
  have a1446 : AllOK s1446 := cons_ok 20647 s1445 a1445 (by decide +kernel)
  have a1447 : AllOK s1447 := cons_ok 20639 s1446 a1446 (by decide +kernel)
  have a1448 : AllOK s1448 := cons_ok 20571 s1447 a1447 (by decide +kernel)
  have a1449 : AllOK s1449 := cons_ok 20551 s1448 a1448 (by decide +kernel)
  have a1450 : AllOK s1450 := cons_ok 20479 s1449 a1449 (by decide +kernel)
  have a1451 : AllOK s1451 := cons_ok 20415 s1450 a1450 (by decide +kernel)
  have a1452 : AllOK s1452 := cons_ok 20391 s1451 a1451 (by decide +kernel)
  have a1453 : AllOK s1453 := cons_ok 20383 s1452 a1452 (by decide +kernel)
  have a1454 : AllOK s1454 := cons_ok 20335 s1453 a1453 (by decide +kernel)
  have a1455 : AllOK s1455 := cons_ok 20327 s1454 a1454 (by decide +kernel)
  have a1456 : AllOK s1456 := cons_ok 20315 s1455 a1455 (by decide +kernel)
  have a1457 : AllOK s1457 := cons_ok 20255 s1456 a1456 (by decide +kernel)
  have a1458 : AllOK s1458 := cons_ok 20251 s1457 a1457 (by decide +kernel)
  have a1459 : AllOK s1459 := cons_ok 20223 s1458 a1458 (by decide +kernel)
  have a1460 : AllOK s1460 := cons_ok 20175 s1459 a1459 (by decide +kernel)
  have a1461 : AllOK s1461 := cons_ok 20159 s1460 a1460 (by decide +kernel)
  have a1462 : AllOK s1462 := cons_ok 20135 s1461 a1461 (by decide +kernel)
  have a1463 : AllOK s1463 := cons_ok 20123 s1462 a1462 (by decide +kernel)
  have a1464 : AllOK s1464 := cons_ok 20095 s1463 a1463 (by decide +kernel)
  have a1465 : AllOK s1465 := cons_ok 20015 s1464 a1464 (by decide +kernel)
  have a1466 : AllOK s1466 := cons_ok 19999 s1465 a1465 (by decide +kernel)
  have a1467 : AllOK s1467 := cons_ok 19995 s1466 a1466 (by decide +kernel)
  have a1468 : AllOK s1468 := cons_ok 19967 s1467 a1467 (by decide +kernel)
  have a1469 : AllOK s1469 := cons_ok 19951 s1468 a1468 (by decide +kernel)
  have a1470 : AllOK s1470 := cons_ok 19903 s1469 a1469 (by decide +kernel)
  have a1471 : AllOK s1471 := cons_ok 19871 s1470 a1470 (by decide +kernel)
  have a1472 : AllOK s1472 := cons_ok 19815 s1471 a1471 (by decide +kernel)
  have a1473 : AllOK s1473 := cons_ok 19783 s1472 a1472 (by decide +kernel)
  have a1474 : AllOK s1474 := cons_ok 19775 s1473 a1473 (by decide +kernel)
  have a1475 : AllOK s1475 := cons_ok 19759 s1474 a1474 (by decide +kernel)
  have a1476 : AllOK s1476 := cons_ok 19739 s1475 a1475 (by decide +kernel)
  have a1477 : AllOK s1477 := cons_ok 19711 s1476 a1476 (by decide +kernel)
  have a1478 : AllOK s1478 := cons_ok 19695 s1477 a1477 (by decide +kernel)
  have a1479 : AllOK s1479 := cons_ok 19663 s1478 a1478 (by decide +kernel)
  have a1480 : AllOK s1480 := cons_ok 19647 s1479 a1479 (by decide +kernel)
  have a1481 : AllOK s1481 := cons_ok 19615 s1480 a1480 (by decide +kernel)
  have a1482 : AllOK s1482 := cons_ok 19611 s1481 a1481 (by decide +kernel)
  have a1483 : AllOK s1483 := cons_ok 19583 s1482 a1482 (by decide +kernel)
  have a1484 : AllOK s1484 := cons_ok 19567 s1483 a1483 (by decide +kernel)
  have a1485 : AllOK s1485 := cons_ok 19559 s1484 a1484 (by decide +kernel)
  have a1486 : AllOK s1486 := cons_ok 19487 s1485 a1485 (by decide +kernel)
  have a1487 : AllOK s1487 := cons_ok 19483 s1486 a1486 (by decide +kernel)
  have a1488 : AllOK s1488 := cons_ok 19455 s1487 a1487 (by decide +kernel)
  have a1489 : AllOK s1489 := cons_ok 19439 s1488 a1488 (by decide +kernel)
  have a1490 : AllOK s1490 := cons_ok 19391 s1489 a1489 (by decide +kernel)
  have a1491 : AllOK s1491 := cons_ok 19327 s1490 a1490 (by decide +kernel)
  have a1492 : AllOK s1492 := cons_ok 19311 s1491 a1491 (by decide +kernel)
  have a1493 : AllOK s1493 := cons_ok 19303 s1492 a1492 (by decide +kernel)
  have a1494 : AllOK s1494 := cons_ok 19271 s1493 a1493 (by decide +kernel)
  have a1495 : AllOK s1495 := cons_ok 19263 s1494 a1494 (by decide +kernel)
  have a1496 : AllOK s1496 := cons_ok 19227 s1495 a1495 (by decide +kernel)
  have a1497 : AllOK s1497 := cons_ok 19195 s1496 a1496 (by decide +kernel)
  have a1498 : AllOK s1498 := cons_ok 19183 s1497 a1497 (by decide +kernel)
  have a1499 : AllOK s1499 := cons_ok 19175 s1498 a1498 (by decide +kernel)
  have a1500 : AllOK s1500 := cons_ok 19103 s1499 a1499 (by decide +kernel)
  have a1501 : AllOK s1501 := cons_ok 19071 s1500 a1500 (by decide +kernel)
  have a1502 : AllOK s1502 := cons_ok 19055 s1501 a1501 (by decide +kernel)
  have a1503 : AllOK s1503 := cons_ok 18943 s1502 a1502 (by decide +kernel)
  have a1504 : AllOK s1504 := cons_ok 18927 s1503 a1503 (by decide +kernel)
  have a1505 : AllOK s1505 := cons_ok 18911 s1504 a1504 (by decide +kernel)
  have a1506 : AllOK s1506 := cons_ok 18879 s1505 a1505 (by decide +kernel)
  have a1507 : AllOK s1507 := cons_ok 18847 s1506 a1506 (by decide +kernel)
  have a1508 : AllOK s1508 := cons_ok 18843 s1507 a1507 (by decide +kernel)
  have a1509 : AllOK s1509 := cons_ok 18791 s1508 a1508 (by decide +kernel)
  have a1510 : AllOK s1510 := cons_ok 18759 s1509 a1509 (by decide +kernel)
  have a1511 : AllOK s1511 := cons_ok 18687 s1510 a1510 (by decide +kernel)
  have a1512 : AllOK s1512 := cons_ok 18683 s1511 a1511 (by decide +kernel)
  have a1513 : AllOK s1513 := cons_ok 18671 s1512 a1512 (by decide +kernel)
  have a1514 : AllOK s1514 := cons_ok 18663 s1513 a1513 (by decide +kernel)
  have a1515 : AllOK s1515 := cons_ok 18599 s1514 a1514 (by decide +kernel)
  have a1516 : AllOK s1516 := cons_ok 18591 s1515 a1515 (by decide +kernel)
  have a1517 : AllOK s1517 := cons_ok 18543 s1516 a1516 (by decide +kernel)
  have a1518 : AllOK s1518 := cons_ok 18535 s1517 a1517 (by decide +kernel)
  have a1519 : AllOK s1519 := cons_ok 18503 s1518 a1518 (by decide +kernel)
  have a1520 : AllOK s1520 := cons_ok 18495 s1519 a1519 (by decide +kernel)
  have a1521 : AllOK s1521 := cons_ok 18431 s1520 a1520 (by decide +kernel)
  have a1522 : AllOK s1522 := cons_ok 18427 s1521 a1521 (by decide +kernel)
  have a1523 : AllOK s1523 := cons_ok 18335 s1522 a1522 (by decide +kernel)
  have a1524 : AllOK s1524 := cons_ok 18303 s1523 a1523 (by decide +kernel)
  have a1525 : AllOK s1525 := cons_ok 18287 s1524 a1524 (by decide +kernel)
  have a1526 : AllOK s1526 := cons_ok 18279 s1525 a1525 (by decide +kernel)
  have a1527 : AllOK s1527 := cons_ok 18267 s1526 a1526 (by decide +kernel)
  have a1528 : AllOK s1528 := cons_ok 18247 s1527 a1527 (by decide +kernel)
  have a1529 : AllOK s1529 := cons_ok 18203 s1528 a1528 (by decide +kernel)
  have a1530 : AllOK s1530 := cons_ok 18175 s1529 a1529 (by decide +kernel)
  have a1531 : AllOK s1531 := cons_ok 18151 s1530 a1530 (by decide +kernel)
  have a1532 : AllOK s1532 := cons_ok 18127 s1531 a1531 (by decide +kernel)
  have a1533 : AllOK s1533 := cons_ok 18079 s1532 a1532 (by decide +kernel)
  have a1534 : AllOK s1534 := cons_ok 18075 s1533 a1533 (by decide +kernel)
  have a1535 : AllOK s1535 := cons_ok 18047 s1534 a1534 (by decide +kernel)
  have a1536 : AllOK s1536 := cons_ok 18023 s1535 a1535 (by decide +kernel)
  have a1537 : AllOK s1537 := cons_ok 17967 s1536 a1536 (by decide +kernel)
  have a1538 : AllOK s1538 := cons_ok 17919 s1537 a1537 (by decide +kernel)
  have a1539 : AllOK s1539 := cons_ok 17903 s1538 a1538 (by decide +kernel)
  have a1540 : AllOK s1540 := cons_ok 17895 s1539 a1539 (by decide +kernel)
  have a1541 : AllOK s1541 := cons_ok 17887 s1540 a1540 (by decide +kernel)
  have a1542 : AllOK s1542 := cons_ok 17871 s1541 a1541 (by decide +kernel)
  have a1543 : AllOK s1543 := cons_ok 17855 s1542 a1542 (by decide +kernel)
  have a1544 : AllOK s1544 := cons_ok 17823 s1543 a1543 (by decide +kernel)
  have a1545 : AllOK s1545 := cons_ok 17791 s1544 a1544 (by decide +kernel)
  have a1546 : AllOK s1546 := cons_ok 17691 s1545 a1545 (by decide +kernel)
  have a1547 : AllOK s1547 := cons_ok 17663 s1546 a1546 (by decide +kernel)
  have a1548 : AllOK s1548 := cons_ok 17647 s1547 a1547 (by decide +kernel)
  have a1549 : AllOK s1549 := cons_ok 17639 s1548 a1548 (by decide +kernel)
  have a1550 : AllOK s1550 := cons_ok 17567 s1549 a1549 (by decide +kernel)
  have a1551 : AllOK s1551 := cons_ok 17563 s1550 a1550 (by decide +kernel)
  have a1552 : AllOK s1552 := cons_ok 17535 s1551 a1551 (by decide +kernel)
  have a1553 : AllOK s1553 := cons_ok 17499 s1552 a1552 (by decide +kernel)
  have a1554 : AllOK s1554 := cons_ok 17439 s1553 a1553 (by decide +kernel)
  have a1555 : AllOK s1555 := cons_ok 17435 s1554 a1554 (by decide +kernel)
  have a1556 : AllOK s1556 := cons_ok 17407 s1555 a1555 (by decide +kernel)
  have a1557 : AllOK s1557 := cons_ok 17375 s1556 a1556 (by decide +kernel)
  have a1558 : AllOK s1558 := cons_ok 17343 s1557 a1557 (by decide +kernel)
  have a1559 : AllOK s1559 := cons_ok 17279 s1558 a1558 (by decide +kernel)
  have a1560 : AllOK s1560 := cons_ok 17255 s1559 a1559 (by decide +kernel)
  have a1561 : AllOK s1561 := cons_ok 17243 s1560 a1560 (by decide +kernel)
  have a1562 : AllOK s1562 := cons_ok 17215 s1561 a1561 (by decide +kernel)
  have a1563 : AllOK s1563 := cons_ok 17179 s1562 a1562 (by decide +kernel)
  have a1564 : AllOK s1564 := cons_ok 17151 s1563 a1563 (by decide +kernel)
  have a1565 : AllOK s1565 := cons_ok 17087 s1564 a1564 (by decide +kernel)
  have a1566 : AllOK s1566 := cons_ok 17051 s1565 a1565 (by decide +kernel)
  have a1567 : AllOK s1567 := cons_ok 17023 s1566 a1566 (by decide +kernel)
  have a1568 : AllOK s1568 := cons_ok 16987 s1567 a1567 (by decide +kernel)
  have a1569 : AllOK s1569 := cons_ok 16943 s1568 a1568 (by decide +kernel)
  have a1570 : AllOK s1570 := cons_ok 16895 s1569 a1569 (by decide +kernel)
  have a1571 : AllOK s1571 := cons_ok 16879 s1570 a1570 (by decide +kernel)
  have a1572 : AllOK s1572 := cons_ok 16799 s1571 a1571 (by decide +kernel)
  have a1573 : AllOK s1573 := cons_ok 16795 s1572 a1572 (by decide +kernel)
  have a1574 : AllOK s1574 := cons_ok 16711 s1573 a1573 (by decide +kernel)
  have a1575 : AllOK s1575 := cons_ok 16703 s1574 a1574 (by decide +kernel)
  have a1576 : AllOK s1576 := cons_ok 16667 s1575 a1575 (by decide +kernel)
  have a1577 : AllOK s1577 := cons_ok 16623 s1576 a1576 (by decide +kernel)
  have a1578 : AllOK s1578 := cons_ok 16607 s1577 a1577 (by decide +kernel)
  have a1579 : AllOK s1579 := cons_ok 16551 s1578 a1578 (by decide +kernel)
  have a1580 : AllOK s1580 := cons_ok 16543 s1579 a1579 (by decide +kernel)
  have a1581 : AllOK s1581 := cons_ok 16539 s1580 a1580 (by decide +kernel)
  have a1582 : AllOK s1582 := cons_ok 16495 s1581 a1581 (by decide +kernel)
  have a1583 : AllOK s1583 := cons_ok 16487 s1582 a1582 (by decide +kernel)
  have a1584 : AllOK s1584 := cons_ok 16475 s1583 a1583 (by decide +kernel)
  have a1585 : AllOK s1585 := cons_ok 16447 s1584 a1584 (by decide +kernel)
  have a1586 : AllOK s1586 := cons_ok 16415 s1585 a1585 (by decide +kernel)
  exact a1586

set_option maxRecDepth 100000 in
theorem blk1 : AllOK s1852 := by
  have a1586 : AllOK s1586 := blk2
  have a1587 : AllOK s1587 := cons_ok 16383 s1586 a1586 (by decide +kernel)
  have a1588 : AllOK s1588 := cons_ok 16379 s1587 a1587 (by decide +kernel)
  have a1589 : AllOK s1589 := cons_ok 16367 s1588 a1588 (by decide +kernel)
  have a1590 : AllOK s1590 := cons_ok 16319 s1589 a1589 (by decide +kernel)
  have a1591 : AllOK s1591 := cons_ok 16255 s1590 a1590 (by decide +kernel)
  have a1592 : AllOK s1592 := cons_ok 16231 s1591 a1591 (by decide +kernel)
  have a1593 : AllOK s1593 := cons_ok 16219 s1592 a1592 (by decide +kernel)
  have a1594 : AllOK s1594 := cons_ok 16155 s1593 a1593 (by decide +kernel)
  have a1595 : AllOK s1595 := cons_ok 16127 s1594 a1594 (by decide +kernel)
  have a1596 : AllOK s1596 := cons_ok 16111 s1595 a1595 (by decide +kernel)
  have a1597 : AllOK s1597 := cons_ok 16079 s1596 a1596 (by decide +kernel)
  have a1598 : AllOK s1598 := cons_ok 16063 s1597 a1597 (by decide +kernel)
  have a1599 : AllOK s1599 := cons_ok 16031 s1598 a1598 (by decide +kernel)
  have a1600 : AllOK s1600 := cons_ok 15999 s1599 a1599 (by decide +kernel)
  have a1601 : AllOK s1601 := cons_ok 15975 s1600 a1600 (by decide +kernel)
  have a1602 : AllOK s1602 := cons_ok 15903 s1601 a1601 (by decide +kernel)
  have a1603 : AllOK s1603 := cons_ok 15899 s1602 a1602 (by decide +kernel)
  have a1604 : AllOK s1604 := cons_ok 15871 s1603 a1603 (by decide +kernel)
  have a1605 : AllOK s1605 := cons_ok 15807 s1604 a1604 (by decide +kernel)
  have a1606 : AllOK s1606 := cons_ok 15775 s1605 a1605 (by decide +kernel)
  have a1607 : AllOK s1607 := cons_ok 15719 s1606 a1606 (by decide +kernel)
  have a1608 : AllOK s1608 := cons_ok 15679 s1607 a1607 (by decide +kernel)
  have a1609 : AllOK s1609 := cons_ok 15663 s1608 a1608 (by decide +kernel)
  have a1610 : AllOK s1610 := cons_ok 15615 s1609 a1609 (by decide +kernel)
  have a1611 : AllOK s1611 := cons_ok 15611 s1610 a1610 (by decide +kernel)
  have a1612 : AllOK s1612 := cons_ok 15551 s1611 a1611 (by decide +kernel)
  have a1613 : AllOK s1613 := cons_ok 15527 s1612 a1612 (by decide +kernel)
  have a1614 : AllOK s1614 := cons_ok 15519 s1613 a1613 (by decide +kernel)
  have a1615 : AllOK s1615 := cons_ok 15471 s1614 a1614 (by decide +kernel)
  have a1616 : AllOK s1616 := cons_ok 15463 s1615 a1615 (by decide +kernel)
  have a1617 : AllOK s1617 := cons_ok 15391 s1616 a1616 (by decide +kernel)
  have a1618 : AllOK s1618 := cons_ok 15387 s1617 a1617 (by decide +kernel)
  have a1619 : AllOK s1619 := cons_ok 15359 s1618 a1618 (by decide +kernel)
  have a1620 : AllOK s1620 := cons_ok 15355 s1619 a1619 (by decide +kernel)
  have a1621 : AllOK s1621 := cons_ok 15327 s1620 a1620 (by decide +kernel)
  have a1622 : AllOK s1622 := cons_ok 15231 s1621 a1621 (by decide +kernel)
  have a1623 : AllOK s1623 := cons_ok 15135 s1622 a1622 (by decide +kernel)
  have a1624 : AllOK s1624 := cons_ok 15131 s1623 a1623 (by decide +kernel)
  have a1625 : AllOK s1625 := cons_ok 15099 s1624 a1624 (by decide +kernel)
  have a1626 : AllOK s1626 := cons_ok 15087 s1625 a1625 (by decide +kernel)
  have a1627 : AllOK s1627 := cons_ok 15079 s1626 a1626 (by decide +kernel)
  have a1628 : AllOK s1628 := cons_ok 15055 s1627 a1627 (by decide +kernel)
  have a1629 : AllOK s1629 := cons_ok 15039 s1628 a1628 (by decide +kernel)
  have a1630 : AllOK s1630 := cons_ok 15015 s1629 a1629 (by decide +kernel)
  have a1631 : AllOK s1631 := cons_ok 15003 s1630 a1630 (by decide +kernel)
  have a1632 : AllOK s1632 := cons_ok 14975 s1631 a1631 (by decide +kernel)
  have a1633 : AllOK s1633 := cons_ok 14959 s1632 a1632 (by decide +kernel)
  have a1634 : AllOK s1634 := cons_ok 14951 s1633 a1633 (by decide +kernel)
  have a1635 : AllOK s1635 := cons_ok 14847 s1634 a1634 (by decide +kernel)
  have a1636 : AllOK s1636 := cons_ok 14831 s1635 a1635 (by decide +kernel)
  have a1637 : AllOK s1637 := cons_ok 14815 s1636 a1636 (by decide +kernel)
  have a1638 : AllOK s1638 := cons_ok 14783 s1637 a1637 (by decide +kernel)
  have a1639 : AllOK s1639 := cons_ok 14719 s1638 a1638 (by decide +kernel)
  have a1640 : AllOK s1640 := cons_ok 14695 s1639 a1639 (by decide +kernel)
  have a1641 : AllOK s1641 := cons_ok 14663 s1640 a1640 (by decide +kernel)
  have a1642 : AllOK s1642 := cons_ok 14655 s1641 a1641 (by decide +kernel)
  have a1643 : AllOK s1643 := cons_ok 14619 s1642 a1642 (by decide +kernel)
  have a1644 : AllOK s1644 := cons_ok 14591 s1643 a1643 (by decide +kernel)
  have a1645 : AllOK s1645 := cons_ok 14587 s1644 a1644 (by decide +kernel)
  have a1646 : AllOK s1646 := cons_ok 14575 s1645 a1645 (by decide +kernel)
  have a1647 : AllOK s1647 := cons_ok 14559 s1646 a1646 (by decide +kernel)
  have a1648 : AllOK s1648 := cons_ok 14495 s1647 a1647 (by decide +kernel)
  have a1649 : AllOK s1649 := cons_ok 14463 s1648 a1648 (by decide +kernel)
  have a1650 : AllOK s1650 := cons_ok 14447 s1649 a1649 (by decide +kernel)
  have a1651 : AllOK s1651 := cons_ok 14427 s1650 a1650 (by decide +kernel)
  have a1652 : AllOK s1652 := cons_ok 14367 s1651 a1651 (by decide +kernel)
  have a1653 : AllOK s1653 := cons_ok 14335 s1652 a1652 (by decide +kernel)
  have a1654 : AllOK s1654 := cons_ok 14331 s1653 a1653 (by decide +kernel)
  have a1655 : AllOK s1655 := cons_ok 14247 s1654 a1654 (by decide +kernel)
  have a1656 : AllOK s1656 := cons_ok 14191 s1655 a1655 (by decide +kernel)
  have a1657 : AllOK s1657 := cons_ok 14183 s1656 a1656 (by decide +kernel)
  have a1658 : AllOK s1658 := cons_ok 14107 s1657 a1657 (by decide +kernel)
  have a1659 : AllOK s1659 := cons_ok 14079 s1658 a1658 (by decide +kernel)
  have a1660 : AllOK s1660 := cons_ok 14055 s1659 a1659 (by decide +kernel)
  have a1661 : AllOK s1661 := cons_ok 13983 s1660 a1660 (by decide +kernel)
  have a1662 : AllOK s1662 := cons_ok 13871 s1661 a1661 (by decide +kernel)
  have a1663 : AllOK s1663 := cons_ok 13823 s1662 a1662 (by decide +kernel)
  have a1664 : AllOK s1664 := cons_ok 13791 s1663 a1663 (by decide +kernel)
  have a1665 : AllOK s1665 := cons_ok 13775 s1664 a1664 (by decide +kernel)
  have a1666 : AllOK s1666 := cons_ok 13759 s1665 a1665 (by decide +kernel)
  have a1667 : AllOK s1667 := cons_ok 13727 s1666 a1666 (by decide +kernel)
  have a1668 : AllOK s1668 := cons_ok 13639 s1667 a1667 (by decide +kernel)
  have a1669 : AllOK s1669 := cons_ok 13595 s1668 a1668 (by decide +kernel)
  have a1670 : AllOK s1670 := cons_ok 13551 s1669 a1669 (by decide +kernel)
  have a1671 : AllOK s1671 := cons_ok 13543 s1670 a1670 (by decide +kernel)
  have a1672 : AllOK s1672 := cons_ok 13503 s1671 a1671 (by decide +kernel)
  have a1673 : AllOK s1673 := cons_ok 13479 s1672 a1672 (by decide +kernel)
  have a1674 : AllOK s1674 := cons_ok 13471 s1673 a1673 (by decide +kernel)
  have a1675 : AllOK s1675 := cons_ok 13439 s1674 a1674 (by decide +kernel)
  have a1676 : AllOK s1676 := cons_ok 13423 s1675 a1675 (by decide +kernel)
  have a1677 : AllOK s1677 := cons_ok 13415 s1676 a1676 (by decide +kernel)
  have a1678 : AllOK s1678 := cons_ok 13403 s1677 a1677 (by decide +kernel)
  have a1679 : AllOK s1679 := cons_ok 13359 s1678 a1678 (by decide +kernel)
  have a1680 : AllOK s1680 := cons_ok 13343 s1679 a1679 (by decide +kernel)
  have a1681 : AllOK s1681 := cons_ok 13311 s1680 a1680 (by decide +kernel)
  have a1682 : AllOK s1682 := cons_ok 13247 s1681 a1681 (by decide +kernel)
  have a1683 : AllOK s1683 := cons_ok 13183 s1682 a1682 (by decide +kernel)
  have a1684 : AllOK s1684 := cons_ok 13159 s1683 a1683 (by decide +kernel)
  have a1685 : AllOK s1685 := cons_ok 13127 s1684 a1684 (by decide +kernel)
  have a1686 : AllOK s1686 := cons_ok 13083 s1685 a1685 (by decide +kernel)
  have a1687 : AllOK s1687 := cons_ok 13055 s1686 a1686 (by decide +kernel)
  have a1688 : AllOK s1688 := cons_ok 13039 s1687 a1687 (by decide +kernel)
  have a1689 : AllOK s1689 := cons_ok 13031 s1688 a1688 (by decide +kernel)
  have a1690 : AllOK s1690 := cons_ok 12991 s1689 a1689 (by decide +kernel)
  have a1691 : AllOK s1691 := cons_ok 12959 s1690 a1690 (by decide +kernel)
  have a1692 : AllOK s1692 := cons_ok 12955 s1691 a1691 (by decide +kernel)
  have a1693 : AllOK s1693 := cons_ok 12927 s1692 a1692 (by decide +kernel)
  have a1694 : AllOK s1694 := cons_ok 12911 s1693 a1693 (by decide +kernel)
  have a1695 : AllOK s1695 := cons_ok 12891 s1694 a1694 (by decide +kernel)
  have a1696 : AllOK s1696 := cons_ok 12847 s1695 a1695 (by decide +kernel)
  have a1697 : AllOK s1697 := cons_ok 12831 s1696 a1696 (by decide +kernel)
  have a1698 : AllOK s1698 := cons_ok 12783 s1697 a1697 (by decide +kernel)
  have a1699 : AllOK s1699 := cons_ok 12767 s1698 a1698 (by decide +kernel)
  have a1700 : AllOK s1700 := cons_ok 12735 s1699 a1699 (by decide +kernel)
  have a1701 : AllOK s1701 := cons_ok 12703 s1700 a1700 (by decide +kernel)
  have a1702 : AllOK s1702 := cons_ok 12607 s1701 a1701 (by decide +kernel)
  have a1703 : AllOK s1703 := cons_ok 12591 s1702 a1702 (by decide +kernel)
  have a1704 : AllOK s1704 := cons_ok 12539 s1703 a1703 (by decide +kernel)
  have a1705 : AllOK s1705 := cons_ok 12527 s1704 a1704 (by decide +kernel)
  have a1706 : AllOK s1706 := cons_ok 12479 s1705 a1705 (by decide +kernel)
  have a1707 : AllOK s1707 := cons_ok 12455 s1706 a1706 (by decide +kernel)
  have a1708 : AllOK s1708 := cons_ok 12447 s1707 a1707 (by decide +kernel)
  have a1709 : AllOK s1709 := cons_ok 12399 s1708 a1708 (by decide +kernel)
  have a1710 : AllOK s1710 := cons_ok 12379 s1709 a1709 (by decide +kernel)
  have a1711 : AllOK s1711 := cons_ok 12359 s1710 a1710 (by decide +kernel)
  have a1712 : AllOK s1712 := cons_ok 12335 s1711 a1711 (by decide +kernel)
  have a1713 : AllOK s1713 := cons_ok 12315 s1712 a1712 (by decide +kernel)
  have a1714 : AllOK s1714 := cons_ok 12287 s1713 a1713 (by decide +kernel)
  have a1715 : AllOK s1715 := cons_ok 12223 s1714 a1714 (by decide +kernel)
  have a1716 : AllOK s1716 := cons_ok 12199 s1715 a1715 (by decide +kernel)
  have a1717 : AllOK s1717 := cons_ok 12191 s1716 a1716 (by decide +kernel)
  have a1718 : AllOK s1718 := cons_ok 12135 s1717 a1717 (by decide +kernel)
  have a1719 : AllOK s1719 := cons_ok 12123 s1718 a1718 (by decide +kernel)
  have a1720 : AllOK s1720 := cons_ok 12059 s1719 a1719 (by decide +kernel)
  have a1721 : AllOK s1721 := cons_ok 12031 s1720 a1720 (by decide +kernel)
  have a1722 : AllOK s1722 := cons_ok 12015 s1721 a1721 (by decide +kernel)
  have a1723 : AllOK s1723 := cons_ok 11983 s1722 a1722 (by decide +kernel)
  have a1724 : AllOK s1724 := cons_ok 11935 s1723 a1723 (by decide +kernel)
  have a1725 : AllOK s1725 := cons_ok 11931 s1724 a1724 (by decide +kernel)
  have a1726 : AllOK s1726 := cons_ok 11903 s1725 a1725 (by decide +kernel)
  have a1727 : AllOK s1727 := cons_ok 11803 s1726 a1726 (by decide +kernel)
  have a1728 : AllOK s1728 := cons_ok 11775 s1727 a1727 (by decide +kernel)
  have a1729 : AllOK s1729 := cons_ok 11759 s1728 a1728 (by decide +kernel)
  have a1730 : AllOK s1730 := cons_ok 11711 s1729 a1729 (by decide +kernel)
  have a1731 : AllOK s1731 := cons_ok 11623 s1730 a1730 (by decide +kernel)
  have a1732 : AllOK s1732 := cons_ok 11591 s1731 a1731 (by decide +kernel)
  have a1733 : AllOK s1733 := cons_ok 11583 s1732 a1732 (by decide +kernel)
  have a1734 : AllOK s1734 := cons_ok 11547 s1733 a1733 (by decide +kernel)
  have a1735 : AllOK s1735 := cons_ok 11519 s1734 a1734 (by decide +kernel)
  have a1736 : AllOK s1736 := cons_ok 11515 s1735 a1735 (by decide +kernel)
  have a1737 : AllOK s1737 := cons_ok 11503 s1736 a1736 (by decide +kernel)
  have a1738 : AllOK s1738 := cons_ok 11495 s1737 a1737 (by decide +kernel)
  have a1739 : AllOK s1739 := cons_ok 11471 s1738 a1738 (by decide +kernel)
  have a1740 : AllOK s1740 := cons_ok 11455 s1739 a1739 (by decide +kernel)
  have a1741 : AllOK s1741 := cons_ok 11423 s1740 a1740 (by decide +kernel)
  have a1742 : AllOK s1742 := cons_ok 11419 s1741 a1741 (by decide +kernel)
  have a1743 : AllOK s1743 := cons_ok 11391 s1742 a1742 (by decide +kernel)
  have a1744 : AllOK s1744 := cons_ok 11375 s1743 a1743 (by decide +kernel)
  have a1745 : AllOK s1745 := cons_ok 11367 s1744 a1744 (by decide +kernel)
  have a1746 : AllOK s1746 := cons_ok 11355 s1745 a1745 (by decide +kernel)
  have a1747 : AllOK s1747 := cons_ok 11295 s1746 a1746 (by decide +kernel)
  have a1748 : AllOK s1748 := cons_ok 11291 s1747 a1747 (by decide +kernel)
  have a1749 : AllOK s1749 := cons_ok 11263 s1748 a1748 (by decide +kernel)
  have a1750 : AllOK s1750 := cons_ok 11199 s1749 a1749 (by decide +kernel)
  have a1751 : AllOK s1751 := cons_ok 11175 s1750 a1750 (by decide +kernel)
  have a1752 : AllOK s1752 := cons_ok 11135 s1751 a1751 (by decide +kernel)
  have a1753 : AllOK s1753 := cons_ok 11111 s1752 a1752 (by decide +kernel)
  have a1754 : AllOK s1754 := cons_ok 11071 s1753 a1753 (by decide +kernel)
  have a1755 : AllOK s1755 := cons_ok 11039 s1754 a1754 (by decide +kernel)
  have a1756 : AllOK s1756 := cons_ok 11007 s1755 a1755 (by decide +kernel)
  have a1757 : AllOK s1757 := cons_ok 11003 s1756 a1756 (by decide +kernel)
  have a1758 : AllOK s1758 := cons_ok 10991 s1757 a1757 (by decide +kernel)
  have a1759 : AllOK s1759 := cons_ok 10983 s1758 a1758 (by decide +kernel)
  have a1760 : AllOK s1760 := cons_ok 10959 s1759 a1759 (by decide +kernel)
  have a1761 : AllOK s1761 := cons_ok 10943 s1760 a1760 (by decide +kernel)
  have a1762 : AllOK s1762 := cons_ok 10919 s1761 a1761 (by decide +kernel)
  have a1763 : AllOK s1763 := cons_ok 10911 s1762 a1762 (by decide +kernel)
  have a1764 : AllOK s1764 := cons_ok 10879 s1763 a1763 (by decide +kernel)
  have a1765 : AllOK s1765 := cons_ok 10843 s1764 a1764 (by decide +kernel)
  have a1766 : AllOK s1766 := cons_ok 10751 s1765 a1765 (by decide +kernel)
  have a1767 : AllOK s1767 := cons_ok 10719 s1766 a1766 (by decide +kernel)
  have a1768 : AllOK s1768 := cons_ok 10703 s1767 a1767 (by decide +kernel)
  have a1769 : AllOK s1769 := cons_ok 10687 s1768 a1768 (by decide +kernel)
  have a1770 : AllOK s1770 := cons_ok 10651 s1769 a1769 (by decide +kernel)
  have a1771 : AllOK s1771 := cons_ok 10599 s1770 a1770 (by decide +kernel)
  have a1772 : AllOK s1772 := cons_ok 10567 s1771 a1771 (by decide +kernel)
  have a1773 : AllOK s1773 := cons_ok 10495 s1772 a1772 (by decide +kernel)
  have a1774 : AllOK s1774 := cons_ok 10491 s1773 a1773 (by decide +kernel)
  have a1775 : AllOK s1775 := cons_ok 10479 s1774 a1774 (by decide +kernel)
  have a1776 : AllOK s1776 := cons_ok 10471 s1775 a1775 (by decide +kernel)
  have a1777 : AllOK s1777 := cons_ok 10447 s1776 a1776 (by decide +kernel)
  have a1778 : AllOK s1778 := cons_ok 10407 s1777 a1777 (by decide +kernel)
  have a1779 : AllOK s1779 := cons_ok 10399 s1778 a1778 (by decide +kernel)
  have a1780 : AllOK s1780 := cons_ok 10367 s1779 a1779 (by decide +kernel)
  have a1781 : AllOK s1781 := cons_ok 10351 s1780 a1780 (by decide +kernel)
  have a1782 : AllOK s1782 := cons_ok 10343 s1781 a1781 (by decide +kernel)
  have a1783 : AllOK s1783 := cons_ok 10331 s1782 a1782 (by decide +kernel)
  have a1784 : AllOK s1784 := cons_ok 10311 s1783 a1783 (by decide +kernel)
  have a1785 : AllOK s1785 := cons_ok 10303 s1784 a1784 (by decide +kernel)
  have a1786 : AllOK s1786 := cons_ok 10239 s1785 a1785 (by decide +kernel)
  have a1787 : AllOK s1787 := cons_ok 10235 s1786 a1786 (by decide +kernel)
  have a1788 : AllOK s1788 := cons_ok 10143 s1787 a1787 (by decide +kernel)
  have a1789 : AllOK s1789 := cons_ok 10111 s1788 a1788 (by decide +kernel)
  have a1790 : AllOK s1790 := cons_ok 10095 s1789 a1789 (by decide +kernel)
  have a1791 : AllOK s1791 := cons_ok 10087 s1790 a1790 (by decide +kernel)
  have a1792 : AllOK s1792 := cons_ok 10011 s1791 a1791 (by decide +kernel)
  have a1793 : AllOK s1793 := cons_ok 9983 s1792 a1792 (by decide +kernel)
  have a1794 : AllOK s1794 := cons_ok 9967 s1793 a1793 (by decide +kernel)
  have a1795 : AllOK s1795 := cons_ok 9887 s1794 a1794 (by decide +kernel)
  have a1796 : AllOK s1796 := cons_ok 9883 s1795 a1795 (by decide +kernel)
  have a1797 : AllOK s1797 := cons_ok 9855 s1796 a1796 (by decide +kernel)
  have a1798 : AllOK s1798 := cons_ok 9831 s1797 a1797 (by decide +kernel)
  have a1799 : AllOK s1799 := cons_ok 9775 s1798 a1798 (by decide +kernel)
  have a1800 : AllOK s1800 := cons_ok 9727 s1799 a1799 (by decide +kernel)
  have a1801 : AllOK s1801 := cons_ok 9703 s1800 a1800 (by decide +kernel)
  have a1802 : AllOK s1802 := cons_ok 9695 s1801 a1801 (by decide +kernel)
  have a1803 : AllOK s1803 := cons_ok 9663 s1802 a1802 (by decide +kernel)
  have a1804 : AllOK s1804 := cons_ok 9631 s1803 a1803 (by decide +kernel)
  have a1805 : AllOK s1805 := cons_ok 9575 s1804 a1804 (by decide +kernel)
  have a1806 : AllOK s1806 := cons_ok 9535 s1805 a1805 (by decide +kernel)
  have a1807 : AllOK s1807 := cons_ok 9499 s1806 a1806 (by decide +kernel)
  have a1808 : AllOK s1808 := cons_ok 9471 s1807 a1807 (by decide +kernel)
  have a1809 : AllOK s1809 := cons_ok 9467 s1808 a1808 (by decide +kernel)
  have a1810 : AllOK s1810 := cons_ok 9455 s1809 a1809 (by decide +kernel)
  have a1811 : AllOK s1811 := cons_ok 9447 s1810 a1810 (by decide +kernel)
  have a1812 : AllOK s1812 := cons_ok 9343 s1811 a1811 (by decide +kernel)
  have a1813 : AllOK s1813 := cons_ok 9307 s1812 a1812 (by decide +kernel)
  have a1814 : AllOK s1814 := cons_ok 9287 s1813 a1813 (by decide +kernel)
  have a1815 : AllOK s1815 := cons_ok 9247 s1814 a1814 (by decide +kernel)
  have a1816 : AllOK s1816 := cons_ok 9243 s1815 a1815 (by decide +kernel)
  have a1817 : AllOK s1817 := cons_ok 9215 s1816 a1816 (by decide +kernel)
  have a1818 : AllOK s1818 := cons_ok 9183 s1817 a1817 (by decide +kernel)
  have a1819 : AllOK s1819 := cons_ok 9151 s1818 a1818 (by decide +kernel)
  have a1820 : AllOK s1820 := cons_ok 9063 s1819 a1819 (by decide +kernel)
  have a1821 : AllOK s1821 := cons_ok 9031 s1820 a1820 (by decide +kernel)
  have a1822 : AllOK s1822 := cons_ok 9023 s1821 a1821 (by decide +kernel)
  have a1823 : AllOK s1823 := cons_ok 8987 s1822 a1822 (by decide +kernel)
  have a1824 : AllOK s1824 := cons_ok 8959 s1823 a1823 (by decide +kernel)
  have a1825 : AllOK s1825 := cons_ok 8955 s1824 a1824 (by decide +kernel)
  have a1826 : AllOK s1826 := cons_ok 8943 s1825 a1825 (by decide +kernel)
  have a1827 : AllOK s1827 := cons_ok 8935 s1826 a1826 (by decide +kernel)
  have a1828 : AllOK s1828 := cons_ok 8895 s1827 a1827 (by decide +kernel)
  have a1829 : AllOK s1829 := cons_ok 8859 s1828 a1828 (by decide +kernel)
  have a1830 : AllOK s1830 := cons_ok 8831 s1829 a1829 (by decide +kernel)
  have a1831 : AllOK s1831 := cons_ok 8751 s1830 a1830 (by decide +kernel)
  have a1832 : AllOK s1832 := cons_ok 8703 s1831 a1831 (by decide +kernel)
  have a1833 : AllOK s1833 := cons_ok 8687 s1832 a1832 (by decide +kernel)
  have a1834 : AllOK s1834 := cons_ok 8679 s1833 a1833 (by decide +kernel)
  have a1835 : AllOK s1835 := cons_ok 8639 s1834 a1834 (by decide +kernel)
  have a1836 : AllOK s1836 := cons_ok 8607 s1835 a1835 (by decide +kernel)
  have a1837 : AllOK s1837 := cons_ok 8603 s1836 a1836 (by decide +kernel)
  have a1838 : AllOK s1838 := cons_ok 8519 s1837 a1837 (by decide +kernel)
  have a1839 : AllOK s1839 := cons_ok 8511 s1838 a1838 (by decide +kernel)
  have a1840 : AllOK s1840 := cons_ok 8475 s1839 a1839 (by decide +kernel)
  have a1841 : AllOK s1841 := cons_ok 8443 s1840 a1840 (by decide +kernel)
  have a1842 : AllOK s1842 := cons_ok 8415 s1841 a1841 (by decide +kernel)
  have a1843 : AllOK s1843 := cons_ok 8359 s1842 a1842 (by decide +kernel)
  have a1844 : AllOK s1844 := cons_ok 8351 s1843 a1843 (by decide +kernel)
  have a1845 : AllOK s1845 := cons_ok 8319 s1844 a1844 (by decide +kernel)
  have a1846 : AllOK s1846 := cons_ok 8303 s1845 a1845 (by decide +kernel)
  have a1847 : AllOK s1847 := cons_ok 8295 s1846 a1846 (by decide +kernel)
  have a1848 : AllOK s1848 := cons_ok 8283 s1847 a1847 (by decide +kernel)
  have a1849 : AllOK s1849 := cons_ok 8255 s1848 a1848 (by decide +kernel)
  have a1850 : AllOK s1850 := cons_ok 8239 s1849 a1849 (by decide +kernel)
  have a1851 : AllOK s1851 := cons_ok 8223 s1850 a1850 (by decide +kernel)
  have a1852 : AllOK s1852 := cons_ok 8219 s1851 a1851 (by decide +kernel)
  exact a1852

set_option maxRecDepth 100000 in
theorem blk0 : AllOK s2114 := by
  have a1852 : AllOK s1852 := blk1
  have a1853 : AllOK s1853 := cons_ok 8191 s1852 a1852 (by decide +kernel)
  have a1854 : AllOK s1854 := cons_ok 8175 s1853 a1853 (by decide +kernel)
  have a1855 : AllOK s1855 := cons_ok 8127 s1854 a1854 (by decide +kernel)
  have a1856 : AllOK s1856 := cons_ok 8039 s1855 a1855 (by decide +kernel)
  have a1857 : AllOK s1857 := cons_ok 8027 s1856 a1856 (by decide +kernel)
  have a1858 : AllOK s1858 := cons_ok 7999 s1857 a1857 (by decide +kernel)
  have a1859 : AllOK s1859 := cons_ok 7963 s1858 a1858 (by decide +kernel)
  have a1860 : AllOK s1860 := cons_ok 7935 s1859 a1859 (by decide +kernel)
  have a1861 : AllOK s1861 := cons_ok 7919 s1860 a1860 (by decide +kernel)
  have a1862 : AllOK s1862 := cons_ok 7887 s1861 a1861 (by decide +kernel)
  have a1863 : AllOK s1863 := cons_ok 7839 s1862 a1862 (by decide +kernel)
  have a1864 : AllOK s1864 := cons_ok 7807 s1863 a1863 (by decide +kernel)
  have a1865 : AllOK s1865 := cons_ok 7727 s1864 a1864 (by decide +kernel)
  have a1866 : AllOK s1866 := cons_ok 7707 s1865 a1865 (by decide +kernel)
  have a1867 : AllOK s1867 := cons_ok 7679 s1866 a1866 (by decide +kernel)
  have a1868 : AllOK s1868 := cons_ok 7663 s1867 a1867 (by decide +kernel)
  have a1869 : AllOK s1869 := cons_ok 7647 s1868 a1868 (by decide +kernel)
  have a1870 : AllOK s1870 := cons_ok 7615 s1869 a1869 (by decide +kernel)
  have a1871 : AllOK s1871 := cons_ok 7583 s1870 a1870 (by decide +kernel)
  have a1872 : AllOK s1872 := cons_ok 7579 s1871 a1871 (by decide +kernel)
  have a1873 : AllOK s1873 := cons_ok 7527 s1872 a1872 (by decide +kernel)
  have a1874 : AllOK s1874 := cons_ok 7423 s1873 a1873 (by decide +kernel)
  have a1875 : AllOK s1875 := cons_ok 7419 s1874 a1874 (by decide +kernel)
  have a1876 : AllOK s1876 := cons_ok 7407 s1875 a1875 (by decide +kernel)
  have a1877 : AllOK s1877 := cons_ok 7359 s1876 a1876 (by decide +kernel)
  have a1878 : AllOK s1878 := cons_ok 7335 s1877 a1877 (by decide +kernel)
  have a1879 : AllOK s1879 := cons_ok 7327 s1878 a1878 (by decide +kernel)
  have a1880 : AllOK s1880 := cons_ok 7323 s1879 a1879 (by decide +kernel)
  have a1881 : AllOK s1881 := cons_ok 7295 s1880 a1880 (by decide +kernel)
  have a1882 : AllOK s1882 := cons_ok 7279 s1881 a1881 (by decide +kernel)
  have a1883 : AllOK s1883 := cons_ok 7271 s1882 a1882 (by decide +kernel)
  have a1884 : AllOK s1884 := cons_ok 7195 s1883 a1883 (by decide +kernel)
  have a1885 : AllOK s1885 := cons_ok 7167 s1884 a1884 (by decide +kernel)
  have a1886 : AllOK s1886 := cons_ok 7151 s1885 a1885 (by decide +kernel)
  have a1887 : AllOK s1887 := cons_ok 7135 s1886 a1886 (by decide +kernel)
  have a1888 : AllOK s1888 := cons_ok 7039 s1887 a1887 (by decide +kernel)
  have a1889 : AllOK s1889 := cons_ok 6943 s1888 a1888 (by decide +kernel)
  have a1890 : AllOK s1890 := cons_ok 6939 s1889 a1889 (by decide +kernel)
  have a1891 : AllOK s1891 := cons_ok 6911 s1890 a1890 (by decide +kernel)
  have a1892 : AllOK s1892 := cons_ok 6895 s1891 a1891 (by decide +kernel)
  have a1893 : AllOK s1893 := cons_ok 6887 s1892 a1892 (by decide +kernel)
  have a1894 : AllOK s1894 := cons_ok 6863 s1893 a1893 (by decide +kernel)
  have a1895 : AllOK s1895 := cons_ok 6847 s1894 a1894 (by decide +kernel)
  have a1896 : AllOK s1896 := cons_ok 6823 s1895 a1895 (by decide +kernel)
  have a1897 : AllOK s1897 := cons_ok 6811 s1896 a1896 (by decide +kernel)
  have a1898 : AllOK s1898 := cons_ok 6767 s1897 a1897 (by decide +kernel)
  have a1899 : AllOK s1899 := cons_ok 6655 s1898 a1898 (by decide +kernel)
  have a1900 : AllOK s1900 := cons_ok 6623 s1899 a1899 (by decide +kernel)
  have a1901 : AllOK s1901 := cons_ok 6591 s1900 a1900 (by decide +kernel)
  have a1902 : AllOK s1902 := cons_ok 6527 s1901 a1901 (by decide +kernel)
  have a1903 : AllOK s1903 := cons_ok 6471 s1902 a1902 (by decide +kernel)
  have a1904 : AllOK s1904 := cons_ok 6463 s1903 a1903 (by decide +kernel)
  have a1905 : AllOK s1905 := cons_ok 6427 s1904 a1904 (by decide +kernel)
  have a1906 : AllOK s1906 := cons_ok 6399 s1905 a1905 (by decide +kernel)
  have a1907 : AllOK s1907 := cons_ok 6395 s1906 a1906 (by decide +kernel)
  have a1908 : AllOK s1908 := cons_ok 6383 s1907 a1907 (by decide +kernel)
  have a1909 : AllOK s1909 := cons_ok 6367 s1908 a1908 (by decide +kernel)
  have a1910 : AllOK s1910 := cons_ok 6351 s1909 a1909 (by decide +kernel)
  have a1911 : AllOK s1911 := cons_ok 6311 s1910 a1910 (by decide +kernel)
  have a1912 : AllOK s1912 := cons_ok 6303 s1911 a1911 (by decide +kernel)
  have a1913 : AllOK s1913 := cons_ok 6271 s1912 a1912 (by decide +kernel)
  have a1914 : AllOK s1914 := cons_ok 6235 s1913 a1913 (by decide +kernel)
  have a1915 : AllOK s1915 := cons_ok 6191 s1914 a1914 (by decide +kernel)
  have a1916 : AllOK s1916 := cons_ok 6171 s1915 a1915 (by decide +kernel)
  have a1917 : AllOK s1917 := cons_ok 6143 s1916 a1916 (by decide +kernel)
  have a1918 : AllOK s1918 := cons_ok 6139 s1917 a1917 (by decide +kernel)
  have a1919 : AllOK s1919 := cons_ok 6111 s1918 a1918 (by decide +kernel)
  have a1920 : AllOK s1920 := cons_ok 6079 s1919 a1919 (by decide +kernel)
  have a1921 : AllOK s1921 := cons_ok 6055 s1920 a1920 (by decide +kernel)
  have a1922 : AllOK s1922 := cons_ok 6015 s1921 a1921 (by decide +kernel)
  have a1923 : AllOK s1923 := cons_ok 5999 s1922 a1922 (by decide +kernel)
  have a1924 : AllOK s1924 := cons_ok 5991 s1923 a1923 (by decide +kernel)
  have a1925 : AllOK s1925 := cons_ok 5915 s1924 a1924 (by decide +kernel)
  have a1926 : AllOK s1926 := cons_ok 5887 s1925 a1925 (by decide +kernel)
  have a1927 : AllOK s1927 := cons_ok 5839 s1926 a1926 (by decide +kernel)
  have a1928 : AllOK s1928 := cons_ok 5791 s1927 a1927 (by decide +kernel)
  have a1929 : AllOK s1929 := cons_ok 5759 s1928 a1928 (by decide +kernel)
  have a1930 : AllOK s1930 := cons_ok 5735 s1929 a1929 (by decide +kernel)
  have a1931 : AllOK s1931 := cons_ok 5679 s1930 a1930 (by decide +kernel)
  have a1932 : AllOK s1932 := cons_ok 5659 s1931 a1931 (by decide +kernel)
  have a1933 : AllOK s1933 := cons_ok 5567 s1932 a1932 (by decide +kernel)
  have a1934 : AllOK s1934 := cons_ok 5535 s1933 a1933 (by decide +kernel)
  have a1935 : AllOK s1935 := cons_ok 5503 s1934 a1934 (by decide +kernel)
  have a1936 : AllOK s1936 := cons_ok 5479 s1935 a1935 (by decide +kernel)
  have a1937 : AllOK s1937 := cons_ok 5447 s1936 a1936 (by decide +kernel)
  have a1938 : AllOK s1938 := cons_ok 5403 s1937 a1937 (by decide +kernel)
  have a1939 : AllOK s1939 := cons_ok 5359 s1938 a1938 (by decide +kernel)
  have a1940 : AllOK s1940 := cons_ok 5351 s1939 a1939 (by decide +kernel)
  have a1941 : AllOK s1941 := cons_ok 5287 s1940 a1940 (by decide +kernel)
  have a1942 : AllOK s1942 := cons_ok 5279 s1941 a1941 (by decide +kernel)
  have a1943 : AllOK s1943 := cons_ok 5247 s1942 a1942 (by decide +kernel)
  have a1944 : AllOK s1944 := cons_ok 5223 s1943 a1943 (by decide +kernel)
  have a1945 : AllOK s1945 := cons_ok 5211 s1944 a1944 (by decide +kernel)
  have a1946 : AllOK s1946 := cons_ok 5167 s1945 a1945 (by decide +kernel)
  have a1947 : AllOK s1947 := cons_ok 5151 s1946 a1946 (by decide +kernel)
  have a1948 : AllOK s1948 := cons_ok 5147 s1947 a1947 (by decide +kernel)
  have a1949 : AllOK s1949 := cons_ok 5119 s1948 a1948 (by decide +kernel)
  have a1950 : AllOK s1950 := cons_ok 5055 s1949 a1949 (by decide +kernel)
  have a1951 : AllOK s1951 := cons_ok 4967 s1950 a1950 (by decide +kernel)
  have a1952 : AllOK s1952 := cons_ok 4935 s1951 a1951 (by decide +kernel)
  have a1953 : AllOK s1953 := cons_ok 4891 s1952 a1952 (by decide +kernel)
  have a1954 : AllOK s1954 := cons_ok 4863 s1953 a1953 (by decide +kernel)
  have a1955 : AllOK s1955 := cons_ok 4847 s1954 a1954 (by decide +kernel)
  have a1956 : AllOK s1956 := cons_ok 4839 s1955 a1955 (by decide +kernel)
  have a1957 : AllOK s1957 := cons_ok 4767 s1956 a1956 (by decide +kernel)
  have a1958 : AllOK s1958 := cons_ok 4763 s1957 a1957 (by decide +kernel)
  have a1959 : AllOK s1959 := cons_ok 4735 s1958 a1958 (by decide +kernel)
  have a1960 : AllOK s1960 := cons_ok 4719 s1959 a1959 (by decide +kernel)
  have a1961 : AllOK s1961 := cons_ok 4699 s1960 a1960 (by decide +kernel)
  have a1962 : AllOK s1962 := cons_ok 4639 s1961 a1961 (by decide +kernel)
  have a1963 : AllOK s1963 := cons_ok 4607 s1962 a1962 (by decide +kernel)
  have a1964 : AllOK s1964 := cons_ok 4591 s1963 a1963 (by decide +kernel)
  have a1965 : AllOK s1965 := cons_ok 4583 s1964 a1964 (by decide +kernel)
  have a1966 : AllOK s1966 := cons_ok 4575 s1965 a1965 (by decide +kernel)
  have a1967 : AllOK s1967 := cons_ok 4543 s1966 a1966 (by decide +kernel)
  have a1968 : AllOK s1968 := cons_ok 4511 s1967 a1967 (by decide +kernel)
  have a1969 : AllOK s1969 := cons_ok 4423 s1968 a1968 (by decide +kernel)
  have a1970 : AllOK s1970 := cons_ok 4415 s1969 a1969 (by decide +kernel)
  have a1971 : AllOK s1971 := cons_ok 4399 s1970 a1970 (by decide +kernel)
  have a1972 : AllOK s1972 := cons_ok 4351 s1971 a1971 (by decide +kernel)
  have a1973 : AllOK s1973 := cons_ok 4347 s1972 a1972 (by decide +kernel)
  have a1974 : AllOK s1974 := cons_ok 4303 s1973 a1973 (by decide +kernel)
  have a1975 : AllOK s1975 := cons_ok 4263 s1974 a1974 (by decide +kernel)
  have a1976 : AllOK s1976 := cons_ok 4255 s1975 a1975 (by decide +kernel)
  have a1977 : AllOK s1977 := cons_ok 4207 s1976 a1976 (by decide +kernel)
  have a1978 : AllOK s1978 := cons_ok 4167 s1977 a1977 (by decide +kernel)
  have a1979 : AllOK s1979 := cons_ok 4143 s1978 a1978 (by decide +kernel)
  have a1980 : AllOK s1980 := cons_ok 4127 s1979 a1979 (by decide +kernel)
  have a1981 : AllOK s1981 := cons_ok 4123 s1980 a1980 (by decide +kernel)
  have a1982 : AllOK s1982 := cons_ok 4095 s1981 a1981 (by decide +kernel)
  have a1983 : AllOK s1983 := cons_ok 3999 s1982 a1982 (by decide +kernel)
  have a1984 : AllOK s1984 := cons_ok 3951 s1983 a1983 (by decide +kernel)
  have a1985 : AllOK s1985 := cons_ok 3943 s1984 a1984 (by decide +kernel)
  have a1986 : AllOK s1986 := cons_ok 3931 s1985 a1985 (by decide +kernel)
  have a1987 : AllOK s1987 := cons_ok 3871 s1986 a1986 (by decide +kernel)
  have a1988 : AllOK s1988 := cons_ok 3867 s1987 a1987 (by decide +kernel)
  have a1989 : AllOK s1989 := cons_ok 3839 s1988 a1988 (by decide +kernel)
  have a1990 : AllOK s1990 := cons_ok 3823 s1989 a1989 (by decide +kernel)
  have a1991 : AllOK s1991 := cons_ok 3791 s1990 a1990 (by decide +kernel)
  have a1992 : AllOK s1992 := cons_ok 3775 s1991 a1991 (by decide +kernel)
  have a1993 : AllOK s1993 := cons_ok 3751 s1992 a1992 (by decide +kernel)
  have a1994 : AllOK s1994 := cons_ok 3739 s1993 a1993 (by decide +kernel)
  have a1995 : AllOK s1995 := cons_ok 3711 s1994 a1994 (by decide +kernel)
  have a1996 : AllOK s1996 := cons_ok 3631 s1995 a1995 (by decide +kernel)
  have a1997 : AllOK s1997 := cons_ok 3615 s1996 a1996 (by decide +kernel)
  have a1998 : AllOK s1998 := cons_ok 3583 s1997 a1997 (by decide +kernel)
  have a1999 : AllOK s1999 := cons_ok 3567 s1998 a1998 (by decide +kernel)
  have a2000 : AllOK s2000 := cons_ok 3519 s1999 a1999 (by decide +kernel)
  have a2001 : AllOK s2001 := cons_ok 3431 s2000 a2000 (by decide +kernel)
  have a2002 : AllOK s2002 := cons_ok 3399 s2001 a2001 (by decide +kernel)
  have a2003 : AllOK s2003 := cons_ok 3391 s2002 a2002 (by decide +kernel)
  have a2004 : AllOK s2004 := cons_ok 3375 s2003 a2003 (by decide +kernel)
  have a2005 : AllOK s2005 := cons_ok 3355 s2004 a2004 (by decide +kernel)
  have a2006 : AllOK s2006 := cons_ok 3327 s2005 a2005 (by decide +kernel)
  have a2007 : AllOK s2007 := cons_ok 3323 s2006 a2006 (by decide +kernel)
  have a2008 : AllOK s2008 := cons_ok 3311 s2007 a2007 (by decide +kernel)
  have a2009 : AllOK s2009 := cons_ok 3279 s2008 a2008 (by decide +kernel)
  have a2010 : AllOK s2010 := cons_ok 3263 s2009 a2009 (by decide +kernel)
  have a2011 : AllOK s2011 := cons_ok 3231 s2010 a2010 (by decide +kernel)
  have a2012 : AllOK s2012 := cons_ok 3227 s2011 a2011 (by decide +kernel)
  have a2013 : AllOK s2013 := cons_ok 3199 s2012 a2012 (by decide +kernel)
  have a2014 : AllOK s2014 := cons_ok 3183 s2013 a2013 (by decide +kernel)
  have a2015 : AllOK s2015 := cons_ok 3175 s2014 a2014 (by decide +kernel)
  have a2016 : AllOK s2016 := cons_ok 3099 s2015 a2015 (by decide +kernel)
  have a2017 : AllOK s2017 := cons_ok 3071 s2016 a2016 (by decide +kernel)
  have a2018 : AllOK s2018 := cons_ok 3055 s2017 a2017 (by decide +kernel)
  have a2019 : AllOK s2019 := cons_ok 3007 s2018 a2018 (by decide +kernel)
  have a2020 : AllOK s2020 := cons_ok 2943 s2019 a2019 (by decide +kernel)
  have a2021 : AllOK s2021 := cons_ok 2919 s2020 a2020 (by decide +kernel)
  have a2022 : AllOK s2022 := cons_ok 2879 s2021 a2021 (by decide +kernel)
  have a2023 : AllOK s2023 := cons_ok 2843 s2022 a2022 (by decide +kernel)
  have a2024 : AllOK s2024 := cons_ok 2815 s2023 a2023 (by decide +kernel)
  have a2025 : AllOK s2025 := cons_ok 2811 s2024 a2024 (by decide +kernel)
  have a2026 : AllOK s2026 := cons_ok 2751 s2025 a2025 (by decide +kernel)
  have a2027 : AllOK s2027 := cons_ok 2715 s2026 a2026 (by decide +kernel)
  have a2028 : AllOK s2028 := cons_ok 2651 s2027 a2027 (by decide +kernel)
  have a2029 : AllOK s2029 := cons_ok 2559 s2028 a2028 (by decide +kernel)
  have a2030 : AllOK s2030 := cons_ok 2543 s2029 a2029 (by decide +kernel)
  have a2031 : AllOK s2031 := cons_ok 2535 s2030 a2030 (by decide +kernel)
  have a2032 : AllOK s2032 := cons_ok 2527 s2031 a2031 (by decide +kernel)
  have a2033 : AllOK s2033 := cons_ok 2511 s2032 a2032 (by decide +kernel)
  have a2034 : AllOK s2034 := cons_ok 2463 s2033 a2033 (by decide +kernel)
  have a2035 : AllOK s2035 := cons_ok 2459 s2034 a2034 (by decide +kernel)
  have a2036 : AllOK s2036 := cons_ok 2375 s2035 a2035 (by decide +kernel)
  have a2037 : AllOK s2037 := cons_ok 2287 s2036 a2036 (by decide +kernel)
  have a2038 : AllOK s2038 := cons_ok 2255 s2037 a2037 (by decide +kernel)
  have a2039 : AllOK s2039 := cons_ok 2215 s2038 a2038 (by decide +kernel)
  have a2040 : AllOK s2040 := cons_ok 2207 s2039 a2039 (by decide +kernel)
  have a2041 : AllOK s2041 := cons_ok 2175 s2040 a2040 (by decide +kernel)
  have a2042 : AllOK s2042 := cons_ok 2159 s2041 a2041 (by decide +kernel)
  have a2043 : AllOK s2043 := cons_ok 2151 s2042 a2042 (by decide +kernel)
  have a2044 : AllOK s2044 := cons_ok 2139 s2043 a2043 (by decide +kernel)
  have a2045 : AllOK s2045 := cons_ok 2111 s2044 a2044 (by decide +kernel)
  have a2046 : AllOK s2046 := cons_ok 2047 s2045 a2045 (by decide +kernel)
  have a2047 : AllOK s2047 := cons_ok 2043 s2046 a2046 (by decide +kernel)
  have a2048 : AllOK s2048 := cons_ok 1959 s2047 a2047 (by decide +kernel)
  have a2049 : AllOK s2049 := cons_ok 1951 s2048 a2048 (by decide +kernel)
  have a2050 : AllOK s2050 := cons_ok 1919 s2049 a2049 (by decide +kernel)
  have a2051 : AllOK s2051 := cons_ok 1895 s2050 a2050 (by decide +kernel)
  have a2052 : AllOK s2052 := cons_ok 1883 s2051 a2051 (by decide +kernel)
  have a2053 : AllOK s2053 := cons_ok 1863 s2052 a2052 (by decide +kernel)
  have a2054 : AllOK s2054 := cons_ok 1819 s2053 a2053 (by decide +kernel)
  have a2055 : AllOK s2055 := cons_ok 1791 s2054 a2054 (by decide +kernel)
  have a2056 : AllOK s2056 := cons_ok 1767 s2055 a2055 (by decide +kernel)
  have a2057 : AllOK s2057 := cons_ok 1743 s2056 a2056 (by decide +kernel)
  have a2058 : AllOK s2058 := cons_ok 1695 s2057 a2057 (by decide +kernel)
  have a2059 : AllOK s2059 := cons_ok 1691 s2058 a2058 (by decide +kernel)
  have a2060 : AllOK s2060 := cons_ok 1663 s2059 a2059 (by decide +kernel)
  have a2061 : AllOK s2061 := cons_ok 1639 s2060 a2060 (by decide +kernel)
  have a2062 : AllOK s2062 := cons_ok 1583 s2061 a2061 (by decide +kernel)
  have a2063 : AllOK s2063 := cons_ok 1511 s2062 a2062 (by decide +kernel)
  have a2064 : AllOK s2064 := cons_ok 1503 s2063 a2063 (by decide +kernel)
  have a2065 : AllOK s2065 := cons_ok 1487 s2064 a2064 (by decide +kernel)
  have a2066 : AllOK s2066 := cons_ok 1471 s2065 a2065 (by decide +kernel)
  have a2067 : AllOK s2067 := cons_ok 1439 s2066 a2066 (by decide +kernel)
  have a2068 : AllOK s2068 := cons_ok 1407 s2067 a2067 (by decide +kernel)
  have a2069 : AllOK s2069 := cons_ok 1383 s2068 a2068 (by decide +kernel)
  have a2070 : AllOK s2070 := cons_ok 1343 s2069 a2069 (by decide +kernel)
  have a2071 : AllOK s2071 := cons_ok 1307 s2070 a2070 (by decide +kernel)
  have a2072 : AllOK s2072 := cons_ok 1279 s2071 a2071 (by decide +kernel)
  have a2073 : AllOK s2073 := cons_ok 1263 s2072 a2072 (by decide +kernel)
  have a2074 : AllOK s2074 := cons_ok 1255 s2073 a2073 (by decide +kernel)
  have a2075 : AllOK s2075 := cons_ok 1127 s2074 a2074 (by decide +kernel)
  have a2076 : AllOK s2076 := cons_ok 1115 s2075 a2075 (by decide +kernel)
  have a2077 : AllOK s2077 := cons_ok 1055 s2076 a2076 (by decide +kernel)
  have a2078 : AllOK s2078 := cons_ok 1051 s2077 a2077 (by decide +kernel)
  have a2079 : AllOK s2079 := cons_ok 1023 s2078 a2078 (by decide +kernel)
  have a2080 : AllOK s2080 := cons_ok 1007 s2079 a2079 (by decide +kernel)
  have a2081 : AllOK s2081 := cons_ok 991 s2080 a2080 (by decide +kernel)
  have a2082 : AllOK s2082 := cons_ok 959 s2081 a2081 (by decide +kernel)
  have a2083 : AllOK s2083 := cons_ok 927 s2082 a2082 (by decide +kernel)
  have a2084 : AllOK s2084 := cons_ok 895 s2083 a2083 (by decide +kernel)
  have a2085 : AllOK s2085 := cons_ok 871 s2084 a2084 (by decide +kernel)
  have a2086 : AllOK s2086 := cons_ok 795 s2085 a2085 (by decide +kernel)
  have a2087 : AllOK s2087 := cons_ok 763 s2086 a2086 (by decide +kernel)
  have a2088 : AllOK s2088 := cons_ok 751 s2087 a2087 (by decide +kernel)
  have a2089 : AllOK s2089 := cons_ok 743 s2088 a2088 (by decide +kernel)
  have a2090 : AllOK s2090 := cons_ok 703 s2089 a2089 (by decide +kernel)
  have a2091 : AllOK s2091 := cons_ok 671 s2090 a2090 (by decide +kernel)
  have a2092 : AllOK s2092 := cons_ok 667 s2091 a2091 (by decide +kernel)
  have a2093 : AllOK s2093 := cons_ok 639 s2092 a2092 (by decide +kernel)
  have a2094 : AllOK s2094 := cons_ok 511 s2093 a2093 (by decide +kernel)
  have a2095 : AllOK s2095 := cons_ok 495 s2094 a2094 (by decide +kernel)
  have a2096 : AllOK s2096 := cons_ok 487 s2095 a2095 (by decide +kernel)
  have a2097 : AllOK s2097 := cons_ok 447 s2096 a2096 (by decide +kernel)
  have a2098 : AllOK s2098 := cons_ok 327 s2097 a2097 (by decide +kernel)
  have a2099 : AllOK s2099 := cons_ok 319 s2098 a2098 (by decide +kernel)
  have a2100 : AllOK s2100 := cons_ok 283 s2099 a2099 (by decide +kernel)
  have a2101 : AllOK s2101 := cons_ok 251 s2100 a2100 (by decide +kernel)
  have a2102 : AllOK s2102 := cons_ok 239 s2101 a2101 (by decide +kernel)
  have a2103 : AllOK s2103 := cons_ok 223 s2102 a2102 (by decide +kernel)
  have a2104 : AllOK s2104 := cons_ok 167 s2103 a2103 (by decide +kernel)
  have a2105 : AllOK s2105 := cons_ok 159 s2104 a2104 (by decide +kernel)
  have a2106 : AllOK s2106 := cons_ok 155 s2105 a2105 (by decide +kernel)
  have a2107 : AllOK s2107 := cons_ok 111 s2106 a2106 (by decide +kernel)
  have a2108 : AllOK s2108 := cons_ok 103 s2107 a2107 (by decide +kernel)
  have a2109 : AllOK s2109 := cons_ok 91 s2108 a2108 (by decide +kernel)
  have a2110 : AllOK s2110 := cons_ok 71 s2109 a2109 (by decide +kernel)
  have a2111 : AllOK s2111 := cons_ok 63 s2110 a2110 (by decide +kernel)
  have a2112 : AllOK s2112 := cons_ok 47 s2111 a2111 (by decide +kernel)
  have a2113 : AllOK s2113 := cons_ok 31 s2112 a2112 (by decide +kernel)
  have a2114 : AllOK s2114 := cons_ok 27 s2113 a2113 (by decide +kernel)
  exact a2114

theorem wk0 : walk 2048 3 s2114 = true := by decide +kernel
theorem wk1 : walk 2048 8195 s1852 = true := by decide +kernel
theorem wk2 : walk 2048 16387 s1586 = true := by decide +kernel
theorem wk3 : walk 2048 24579 s1321 = true := by decide +kernel
theorem wk4 : walk 2048 32771 s1056 = true := by decide +kernel
theorem wk5 : walk 2048 40963 s794 = true := by decide +kernel
theorem wk6 : walk 2048 49155 s529 = true := by decide +kernel
theorem wk7 : walk 2048 57347 s264 = true := by decide +kernel

theorem all_res (n : ℕ) (h3 : n % 4 = 3) (hN : n < 301989888) : ∃ s, T^[s] n < n := by
  have hn : n % 65536 + 65536 * (n / 65536) = n := Nat.mod_add_div n 65536
  have hq : n % 65536 / 8192 < 8 := by omega
  have key : ∀ q, q < 8 → n % 65536 / 8192 = q →
      ∃ s, T^[s] (n % 65536 + 65536 * (n / 65536)) < n % 65536 + 65536 * (n / 65536) := by
    intro q hq' hqe
    interval_cases q
    · exact sieve_part 2048 3 s2114 (by norm_num) wk0 blk0 (n % 65536) (n / 65536)
        ((n % 65536 - 3) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 8195 s1852 (by norm_num) wk1 blk1 (n % 65536) (n / 65536)
        ((n % 65536 - 8195) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 16387 s1586 (by norm_num) wk2 blk2 (n % 65536) (n / 65536)
        ((n % 65536 - 16387) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 24579 s1321 (by norm_num) wk3 blk3 (n % 65536) (n / 65536)
        ((n % 65536 - 24579) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 32771 s1056 (by norm_num) wk4 blk4 (n % 65536) (n / 65536)
        ((n % 65536 - 32771) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 40963 s794 (by norm_num) wk5 blk5 (n % 65536) (n / 65536)
        ((n % 65536 - 40963) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 49155 s529 (by norm_num) wk6 blk6 (n % 65536) (n / 65536)
        ((n % 65536 - 49155) / 4) (by omega) (by omega) (by omega) (by omega)
    · exact sieve_part 2048 57347 s264 (by norm_num) wk7 blk7 (n % 65536) (n / 65536)
        ((n % 65536 - 57347) / 4) (by omega) (by omega) (by omega) (by omega)
  have h := key _ hq rfl
  rw [hn] at h
  exact h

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
    · obtain ⟨s, hs⟩ := CV.all_res n (by omega) hN
      obtain ⟨j, hj⟩ := CV.Titer_is_iterate s n
      exact ⟨j, by rw [hj]; exact hs⟩
