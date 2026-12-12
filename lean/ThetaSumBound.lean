/-
The elementary bound for the theta-function sum S(k), formalized in Lean 4 with Mathlib.

Companion to the working note "The theta-function sum S(k) at composite k"
(Surjyendu Ray, with Claude), Lemmas 6 and 7, Theorem 8 and Corollary 9.  11 December 2026.
Checked with Lean 4.33.1 and the Mathlib revision pinned by google-deepmind/formal-conjectures
at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.  The file imports Mathlib and
`ThetaSumSplit.lean` (same folder, same note).
-/
import Mathlib
import ThetaSumSplit

/-!
# An elementary bound for the arithmetic sum `S(k)`, and its negative values

Notation as in `ThetaSumSplit.lean`: `S'(h, k)` is the Hardy sum, `S(k) = ∑_{h=1}^{k-1} S'(h, k)`,
`A(k)` is the part of `S(k)` with `h + k` odd, `P(k)` is Pillai's gcd-sum function.

## Main results

* `ThetaSum.k_mul_S'` (Lemma 6, in root-of-unity form): if `h + k` is odd and `ζ` is a primitive
  `2k`-th root of unity, then `k S'(h, k) = ∑_{ν odd, ν < 2k} U(ν) U(ν (h + k))`, where
  `U(m) = (1 + ζ^m) / (1 - ζ^m)`.  For `ζ = exp(π i / k)` one has `U(m) = i cot(π m / (2k))`
  (`ThetaSum.norm_U_zeta` gives the absolute value), so this is the classical formula
  `S'(h, k) = (2/k) ∑_{ν odd, ν < k} cot(π ν / (2k)) tan(π ν h / (2k))`.  No coprimality is assumed.
* `ThetaSum.norm_sum_Fodd_le` (Lemma 7): for every odd `ν`,
  `|∑_{H odd, k ≤ H < 2k} U(ν H)| ≤ C(k)`, where `C(k) = ∑_{a odd, a < k} cot(π a / (2k))`
  (`ThetaSum.Cn`, `ThetaSum.Cn_eq_sum_cot`).
* `ThetaSum.Cn_le`: `C(k) ≤ (k/π)(log k + 2)`.
* `ThetaSum.abs_A_le`, `ThetaSum.abs_A_le_log` (Theorem 8):
  `|A(k)| ≤ (2/k) C(k)^2 ≤ (2/π²) k (log k + 2)²` for every `k ≥ 1`.
* `ThetaSum.abs_S_prime_le`: for an odd prime `p`, `|S(p)| ≤ (2/π²) p (log p + 2)²`
  (Fraser's elementary bound).
* `ThetaSum.pillai_eq_sum_divisors`, `ThetaSum.pillai_mul`, `ThetaSum.pillai_prime_pow`:
  `P(k) = ∑_{d ∣ k} d φ(k/d)`, `P` is multiplicative, and `p P(p^a) = p^a (p + a (p - 1))`.
* `ThetaSum.abs_S_sub_le`, `ThetaSum.S_neg_of_pillai_ge` (Corollary 9(a)): with `e = v₂(k)`,
  `|(e + 2) S(k) - ((e + 2)(k - 1) + [k odd] - P(k))| ≤ (e + 2)(2/π²) k (log k + 2)²`, and
  `S(k) < 0` as soon as `P(k) ≥ (e + 2)(k + (2/π²) k (log k + 2)²)`.
* `ThetaSum.S_neg_3234846615` (Corollary 9(b), first case): `S(3·5·7·11·13·17·19·23·29) < 0`.
* `ThetaSum.S_div_unbounded_below`: for every `N` there is `k ≥ 1` with `S(k) < -N k`; the proof
  takes `k = 105^(30 + N)`.  So `S(k)/k` is unbounded below.  (Corollary 9(c) of the note, which
  gives the order of the minimum, is not formalized.)

## Method

For a primitive `2k`-th root of unity `ζ` and `n ≥ 0`,
`k (-1)^⌊n/k⌋ = ∑_{m < k} ∑_{ν odd, ν < 2k} ζ^(ν n) ζ^(-ν m)` (`ThetaSum.square_wave`).  Summing
the geometric progressions over `m` and over `j` gives the formula for `S'(h, k)`.  Summing over
`h` gives `k A(k) = ∑_ν U(ν) T(ν)` with an inner sum `T(ν)` over the odd `H` in `[k, 2k)`.  If `ν`
is prime to `2k`, the map `H ↦ ± ν H mod 2k` is injective on that range, so `|T(ν)| ≤ C(k)`.  In
general `T(ν)` for the modulus `k` equals `T(ν/g)` for the modulus `k/g`, `g = gcd(ν, k)`, because
whole periods cancel, and `C(k/g) ≤ C(k)`.  Finally `cot y ≤ 1/y` and
`∑_{a odd, a < k} 1/a ≤ 1 + (log k)/2`.
-/

namespace ThetaSum

open Finset

/-! ### Roots of unity -/

/-- `U ζ m = (1 + ζ^m) / (1 - ζ^m)`; for `ζ = exp(π i / k)` this is `i cot(π m / (2k))`. -/
noncomputable def U (ζ : ℂ) (m : ℕ) : ℂ := (1 + ζ ^ m) / (1 - ζ ^ m)

lemma zeta_pow_k {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) : ζ ^ k = -1 := by
  have h2 : IsPrimitiveRoot (ζ ^ k) 2 := hζ.pow (by omega) (mul_comm 2 k)
  exact h2.eq_neg_one_of_two_right

lemma sum_filter_odd_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ ν ∈ (range (2 * k)).filter Odd, f ν = ∑ t ∈ range k, f (2 * t + 1) := by
  rw [Finset.sum_filter, sum_range_two_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : ¬ Odd (2 * t) := by
    rw [Nat.not_odd_iff_even]; exact even_two_mul t
  have h2 : Odd (2 * t + 1) := ⟨t, rfl⟩
  rw [if_neg h1, if_pos h2, zero_add]

lemma sum_odd_pow (k : ℕ) (y : ℂ) (hy : y ^ (2 * k) = 1) :
    ∑ ν ∈ (range (2 * k)).filter Odd, y ^ ν = if y ^ 2 = 1 then (k : ℂ) * y else 0 := by
  rw [sum_filter_odd_range]
  have h : ∀ t ∈ range k, y ^ (2 * t + 1) = y * (y ^ 2) ^ t := by
    intro t _
    rw [pow_succ, pow_mul]; ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
  split_ifs with h1
  · rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  · rw [geom_sum_eq h1, ← pow_mul, hy]; simp

/-- The square wave `(-1)^⌊n/k⌋` as a double sum over a primitive `2k`-th root of unity. -/
lemma square_wave {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) (n : ℕ) :
    ∑ m ∈ range k, ∑ ν ∈ (range (2 * k)).filter Odd, ζ ^ (ν * n) * ζ⁻¹ ^ (ν * m)
      = (k : ℂ) * (-1) ^ (n / k) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζk : ζ ^ k = -1 := zeta_pow_k hk hζ
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) k := hζ.pow (by omega) rfl
  have key : ∀ m ∈ range k, ∑ ν ∈ (range (2 * k)).filter Odd, ζ ^ (ν * n) * ζ⁻¹ ^ (ν * m)
      = if m = n % k then (k : ℂ) * (-1) ^ (n / k) else 0 := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have hterm : ∀ ν ∈ (range (2 * k)).filter Odd,
        ζ ^ (ν * n) * ζ⁻¹ ^ (ν * m) = (ζ ^ n * ζ⁻¹ ^ m) ^ ν := by
      intro ν _
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n ν, mul_comm m ν]
    rw [Finset.sum_congr rfl hterm]
    have hy2k : (ζ ^ n * ζ⁻¹ ^ m) ^ (2 * k) = 1 := by
      have e1 : (ζ ^ n) ^ (2 * k) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have e2 : (ζ⁻¹ ^ m) ^ (2 * k) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, inv_pow, hζ.pow_eq_one, inv_one, one_pow]
      rw [mul_pow, e1, e2, mul_one]
    rw [sum_odd_pow k _ hy2k]
    have hsq : (ζ ^ n * ζ⁻¹ ^ m) ^ 2 = (ζ ^ 2) ^ n * ((ζ ^ 2) ^ m)⁻¹ := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, inv_pow, mul_comm n 2, mul_comm m 2]
    have hiff : (ζ ^ n * ζ⁻¹ ^ m) ^ 2 = 1 ↔ m = n % k := by
      rw [hsq, mul_inv_eq_one₀ (pow_ne_zero _ (pow_ne_zero _ hζ0))]
      constructor
      · intro h
        rw [pow_eq_pow_mod n hζ2.pow_eq_one] at h
        exact (hζ2.pow_inj (Nat.mod_lt n hk) hm' h).symm
      · intro h
        rw [h, ← pow_eq_pow_mod n hζ2.pow_eq_one]
    by_cases hmn : m = n % k
    · rw [if_pos (hiff.mpr hmn), if_pos hmn]
      congr 1
      have hn : ζ ^ n = (-1) ^ (n / k) * ζ ^ (n % k) := by
        conv_lhs => rw [← Nat.div_add_mod n k]
        rw [pow_add, pow_mul, hζk]
      rw [hmn, hn, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hζ0), mul_one]
    · rw [if_neg (fun h => hmn (hiff.mp h)), if_neg hmn]
  rw [Finset.sum_congr rfl key]
  simp [Nat.mod_lt n hk]

lemma U_inv_aux {z : ℂ} (hz : z ≠ 0) : (1 + z⁻¹) / (1 - z⁻¹) = -((1 + z) / (1 - z)) := by
  by_cases h1 : z = 1
  · subst h1; simp
  · have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have h3 : (1 : ℂ) - z⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact h1 (inv_eq_one.mp h.symm)
    field_simp
    ring

/-- `∑_{m<k} ζ^{-ν m} = 1 - U(ν)` for odd `ν`. -/
lemma sum_inv_pow {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) (ν : ℕ)
    (hν : Odd ν) : ∑ m ∈ range k, ζ⁻¹ ^ (ν * m) = 1 - U ζ ν := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζk : ζ ^ k = -1 := zeta_pow_k hk hζ
  have hz1 : ζ ^ ν ≠ 1 := by
    intro h
    have hd := (hζ.pow_eq_one_iff_dvd ν).mp h
    have h2 : 2 ∣ ν := Dvd.dvd.trans (Dvd.intro k rfl) hd
    exact (Nat.not_even_iff_odd.mpr hν) (even_iff_two_dvd.mpr h2)
  have hz0 : ζ ^ ν ≠ 0 := pow_ne_zero _ hζ0
  have hx1 : (ζ ^ ν)⁻¹ ≠ 1 := fun h => hz1 (inv_eq_one.mp h)
  have hxk : ((ζ ^ ν)⁻¹) ^ k = -1 := by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζk, hν.neg_one_pow]; norm_num
  have hterm : ∀ m ∈ range k, ζ⁻¹ ^ (ν * m) = ((ζ ^ ν)⁻¹) ^ m := by
    intro m _; rw [pow_mul, inv_pow]
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hx1, hxk]
  unfold U
  have h1 : (1 : ℂ) - ζ ^ ν ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h2 : (ζ ^ ν)⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hx1
  field_simp
  ring

lemma sum_Ico_pow_of_pow_eq_neg_one {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = -1) :
    ∑ j ∈ Ico 1 k, z ^ j = (1 + z) / (1 - z) := by
  have hz1 : z ≠ 1 := by
    intro h; rw [h, one_pow] at hz; norm_num at hz
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h2 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hfull : ∑ j ∈ range k, z ^ j = (z ^ k - 1) / (z - 1) := geom_sum_eq hz1 k
  have hsplit : ∑ j ∈ range k, z ^ j = 1 + ∑ j ∈ Ico 1 k, z ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]; simp
  rw [hz] at hfull
  have hval : ∑ j ∈ Ico 1 k, z ^ j = (-1 - 1) / (z - 1) - 1 := by
    rw [← hfull, hsplit]; ring
  rw [hval]
  field_simp
  ring

/-- The sum of `U(ν H)` over the odd residues `ν` modulo `2k` vanishes. -/
lemma sum_U_mul_eq_zero {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) (H : ℕ) :
    ∑ ν ∈ (range (2 * k)).filter Odd, U ζ (ν * H) = 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hrefl : ∑ ν ∈ (range (2 * k)).filter Odd, U ζ (ν * H)
      = ∑ ν ∈ (range (2 * k)).filter Odd, U ζ ((2 * k - ν) * H) := by
    refine Finset.sum_nbij' (fun ν => 2 * k - ν) (fun ν => 2 * k - ν) ?_ ?_ ?_ ?_ ?_
    · intro ν hν
      simp only [mem_filter, mem_range, Nat.odd_iff] at hν ⊢
      omega
    · intro ν hν
      simp only [mem_filter, mem_range, Nat.odd_iff] at hν ⊢
      omega
    · intro ν hν
      simp only [mem_filter, mem_range, Nat.odd_iff] at hν
      show 2 * k - (2 * k - ν) = ν
      omega
    · intro ν hν
      simp only [mem_filter, mem_range, Nat.odd_iff] at hν
      show 2 * k - (2 * k - ν) = ν
      omega
    · intro ν hν
      simp only [mem_filter, mem_range, Nat.odd_iff] at hν
      show U ζ (ν * H) = U ζ ((2 * k - (2 * k - ν)) * H)
      have e : 2 * k - (2 * k - ν) = ν := by omega
      rw [e]
  have hneg : ∀ ν ∈ (range (2 * k)).filter Odd, U ζ ((2 * k - ν) * H) = - U ζ (ν * H) := by
    intro ν hν
    simp only [mem_filter, mem_range] at hν
    have hprod : ζ ^ ((2 * k - ν) * H) * ζ ^ (ν * H) = 1 := by
      rw [← pow_add, ← add_mul, Nat.sub_add_cancel hν.1.le, pow_mul, hζ.pow_eq_one, one_pow]
    have hinv : ζ ^ ((2 * k - ν) * H) = (ζ ^ (ν * H))⁻¹ := eq_inv_of_mul_eq_one_left hprod
    unfold U
    rw [hinv]
    exact U_inv_aux (pow_ne_zero _ hζ0)
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hrefl
  have h2 : (2 : ℂ) * ∑ ν ∈ (range (2 * k)).filter Odd, U ζ (ν * H) = 0 := by
    linear_combination hrefl
  simpa using h2

/-- **Finite Fourier formula** (Lemma 6 of the note, in root-of-unity form): for `h + k` odd,
`k S(h, k) = ∑_{ν odd, ν < 2k} U(ν) U(ν (h + k))`. -/
theorem k_mul_S' {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) (h : ℕ)
    (hodd : ¬ Even (h + k)) :
    (k : ℂ) * (S' h k : ℂ) = ∑ ν ∈ (range (2 * k)).filter Odd, U ζ ν * U ζ (ν * (h + k)) := by
  have hHodd : Odd (h + k) := Nat.not_even_iff_odd.mp hodd
  have hζk : ζ ^ k = -1 := zeta_pow_k hk hζ
  have hS : (S' h k : ℂ) = - ∑ j ∈ Ico 1 k, (-1 : ℂ) ^ ((h + k) * j / k) := by
    rw [S'_eq]
    push_cast
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (h + k) * j / k = h * j / k + j := by
      rw [Nat.add_mul, Nat.add_mul_div_left _ _ hk]
    rw [e, show j + 1 + h * j / k = (h * j / k + j) + 1 by ring, pow_succ]
    ring
  have hsw : ∀ j ∈ Ico 1 k, (k : ℂ) * (-1 : ℂ) ^ ((h + k) * j / k)
      = ∑ ν ∈ (range (2 * k)).filter Odd,
          (ζ ^ (ν * (h + k))) ^ j * ∑ m ∈ range k, ζ⁻¹ ^ (ν * m) := by
    intro j _
    rw [← square_wave hk hζ ((h + k) * j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← pow_mul, mul_assoc]
  have hmain : (k : ℂ) * ∑ j ∈ Ico 1 k, (-1 : ℂ) ^ ((h + k) * j / k)
      = ∑ ν ∈ (range (2 * k)).filter Odd, U ζ (ν * (h + k)) * (1 - U ζ ν) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hsw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hνodd : Odd ν := (Finset.mem_filter.mp hν).2
    rw [← Finset.sum_mul, sum_inv_pow hk hζ ν hνodd]
    congr 1
    have hz : (ζ ^ (ν * (h + k))) ^ k = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζk, (hνodd.mul hHodd).neg_one_pow]
    rw [sum_Ico_pow_of_pow_eq_neg_one hk hz]
    rfl
  have hzero := sum_U_mul_eq_zero hk hζ (h + k)
  rw [hS, mul_neg, hmain]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hzero]
  rw [zero_sub, neg_neg]
  exact Finset.sum_congr rfl fun ν _ => mul_comm _ _

/-! ### Sums of periodic functions over whole periods -/

lemma sum_Ico_period_eq_zero (F : ℕ → ℂ) (N : ℕ) (hper : ∀ x, F (x + N) = F x)
    (hz : ∑ x ∈ range N, F x = 0) (t a : ℕ) : ∑ x ∈ Ico a (a + t * N), F x = 0 := by
  have h1 : ∀ a, ∑ x ∈ Ico a (a + N), F x = 0 := by
    intro a
    induction a with
    | zero =>
      rw [Nat.zero_add, ← Finset.range_eq_Ico]
      exact hz
    | succ a ih =>
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp
      have e1 : ∑ x ∈ Ico a (a + 1 + N), F x = F a + ∑ x ∈ Ico (a + 1) (a + 1 + N), F x :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have e2 : ∑ x ∈ Ico a (a + 1 + N), F x = ∑ x ∈ Ico a (a + N), F x + F (a + N) := by
        rw [show a + 1 + N = (a + N) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
      rw [ih, hper, zero_add] at e2
      rw [e2] at e1
      linear_combination (-1 : ℂ) * e1
  induction t with
  | zero => simp
  | succ t ih =>
    have hle : a + t * N ≤ a + (t + 1) * N :=
      Nat.add_le_add_left (Nat.mul_le_mul_right N (Nat.le_succ t)) a
    have hcons := Finset.sum_Ico_consecutive F (Nat.le_add_right a (t * N)) hle
    rw [ih, zero_add] at hcons
    rw [← hcons, show a + (t + 1) * N = (a + t * N) + N by ring]
    exact h1 _

lemma periodic_mul (F : ℕ → ℂ) (N : ℕ) (hper : ∀ x, F (x + N) = F x) (t x : ℕ) :
    F (x + t * N) = F x := by
  induction t with
  | zero => simp
  | succ t ih => rw [show x + (t + 1) * N = (x + t * N) + N by ring, hper, ih]

/-! ### The inner sum -/

/-- `U(ν H)` on odd `H`, and `0` on even `H`. -/
noncomputable def Fodd (ζ : ℂ) (ν H : ℕ) : ℂ := if Odd H then U ζ (ν * H) else 0

lemma Fodd_periodic {k : ℕ} {ζ : ℂ} (hζ : ζ ^ (2 * k) = 1) (ν H : ℕ) :
    Fodd ζ ν (H + 2 * k) = Fodd ζ ν H := by
  unfold Fodd
  have hpar : Odd (H + 2 * k) ↔ Odd H := by
    simp only [Nat.odd_iff]; omega
  have hU : U ζ (ν * (H + 2 * k)) = U ζ (ν * H) := by
    unfold U
    have e : ζ ^ (ν * (H + 2 * k)) = ζ ^ (ν * H) := by
      rw [mul_add, pow_add, mul_comm ν (2 * k), pow_mul ζ (2 * k) ν, hζ, one_pow, mul_one]
    rw [e]
  simp only [hpar, hU]

lemma sum_range_Fodd {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k)) (ν : ℕ) :
    ∑ H ∈ range (2 * k), Fodd ζ ν H = 0 := by
  unfold Fodd
  rw [← Finset.sum_filter, ← sum_U_mul_eq_zero hk hζ ν]
  exact Finset.sum_congr rfl fun H _ => by rw [mul_comm]

lemma U_mod {k : ℕ} {ζ : ℂ} (hζ : ζ ^ (2 * k) = 1) (m : ℕ) : U ζ m = U ζ (m % (2 * k)) := by
  unfold U; rw [pow_eq_pow_mod m hζ]

lemma norm_U_reflect {k : ℕ} {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ : ζ ^ (2 * k) = 1) (r : ℕ)
    (hr : r ≤ 2 * k) : ‖U ζ (2 * k - r)‖ = ‖U ζ r‖ := by
  have hprod : ζ ^ (2 * k - r) * ζ ^ r = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hr, hζ]
  have hinv : ζ ^ (2 * k - r) = (ζ ^ r)⁻¹ := eq_inv_of_mul_eq_one_left hprod
  unfold U
  rw [hinv, U_inv_aux (pow_ne_zero _ hζ0), norm_neg]

lemma U_k_eq_zero {k : ℕ} {ζ : ℂ} (hζk : ζ ^ k = -1) : U ζ k = 0 := by
  unfold U; rw [hζk]; simp

/-- The inner sum for `ν` coprime to `2k` (Lemma 7 of the note, coprime case). -/
lemma norm_sum_Fodd_le_of_coprime {k : ℕ} {ζ : ℂ} (hk : 0 < k) (hζ : IsPrimitiveRoot ζ (2 * k))
    (ν : ℕ) (hcop : Nat.Coprime ν (2 * k)) :
    ‖∑ H ∈ Ico k (2 * k), Fodd ζ ν H‖ ≤ ∑ a ∈ (range k).filter Odd, ‖U ζ a‖ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ζ ^ (2 * k) = 1 := hζ.pow_eq_one
  have hζk : ζ ^ k = -1 := zeta_pow_k hk hζ
  have hνodd : Odd ν := by
    rw [← Nat.not_even_iff_odd]
    intro he
    have h2 : 2 ∣ Nat.gcd ν (2 * k) := Nat.dvd_gcd (even_iff_two_dvd.mp he) (Dvd.intro k rfl)
    rw [Nat.Coprime.gcd_eq_one hcop] at h2
    omega
  let n : ℕ → ℕ := fun H =>
    if (ν * H) % (2 * k) ≤ k then (ν * H) % (2 * k) else 2 * k - (ν * H) % (2 * k)
  have hnorm : ∀ H, ‖U ζ (ν * H)‖ = ‖U ζ (n H)‖ := by
    intro H
    have hr : (ν * H) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    rw [U_mod hζ1 (ν * H)]
    show ‖U ζ ((ν * H) % (2 * k))‖
      = ‖U ζ (if (ν * H) % (2 * k) ≤ k then (ν * H) % (2 * k) else 2 * k - (ν * H) % (2 * k))‖
    split_ifs with hle
    · rfl
    · rw [norm_U_reflect hζ0 hζ1 _ hr.le]
  have hstep1 : ‖∑ H ∈ Ico k (2 * k), Fodd ζ ν H‖
      ≤ ∑ H ∈ (Ico k (2 * k)).filter Odd, ‖U ζ (n H)‖ := by
    unfold Fodd
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun H _ => hnorm H
  have hmaps : ∀ H ∈ (Ico k (2 * k)).filter Odd, n H ∈ (range (k + 1)).filter Odd := by
    intro H hH
    simp only [mem_filter, mem_Ico] at hH
    have hr : (ν * H) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hodd : (ν * H) % (2 * k) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro k rfl)]
      exact Nat.odd_iff.mp (hνodd.mul hH.2)
    simp only [mem_filter, mem_range, Nat.odd_iff]
    show (if (ν * H) % (2 * k) ≤ k then (ν * H) % (2 * k) else 2 * k - (ν * H) % (2 * k)) < k + 1
      ∧ (if (ν * H) % (2 * k) ≤ k then (ν * H) % (2 * k) else 2 * k - (ν * H) % (2 * k)) % 2 = 1
    split_ifs with hle
    · omega
    · omega
  have hinj : Set.InjOn n ((Ico k (2 * k)).filter Odd : Finset ℕ) := by
    intro H1 hH1 H2 hH2 heq
    have hH1' := Finset.mem_filter.mp (Finset.mem_coe.mp hH1)
    have hH2' := Finset.mem_filter.mp (Finset.mem_coe.mp hH2)
    have hb1 := Finset.mem_Ico.mp hH1'.1
    have hb2 := Finset.mem_Ico.mp hH2'.1
    have hr1 : (ν * H1) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hr2 : (ν * H2) % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
    have hcases : (ν * H1) % (2 * k) = (ν * H2) % (2 * k)
        ∨ (ν * H1) % (2 * k) + (ν * H2) % (2 * k) = 2 * k := by
      have heq' : (if (ν * H1) % (2 * k) ≤ k then (ν * H1) % (2 * k)
            else 2 * k - (ν * H1) % (2 * k))
          = (if (ν * H2) % (2 * k) ≤ k then (ν * H2) % (2 * k)
            else 2 * k - (ν * H2) % (2 * k)) := heq
      split_ifs at heq' <;> omega
    rcases hcases with h | h
    · have hmod : H1 ≡ H2 [MOD 2 * k] :=
        Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm hcop) h
      exact Nat.ModEq.eq_of_lt_of_lt hmod (by omega) (by omega)
    · have hdvd : 2 * k ∣ ν * (H1 + H2) := by
        rw [mul_add, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_self]
      have hdvd2 : 2 * k ∣ H1 + H2 := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left hdvd
      obtain ⟨c, hc⟩ := hdvd2
      rcases c with _ | _ | c
      · omega
      · omega
      · have h4 : 2 * k * 2 ≤ 2 * k * (c + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
  have hstep2 : ∑ H ∈ (Ico k (2 * k)).filter Odd, ‖U ζ (n H)‖
      ≤ ∑ a ∈ (range (k + 1)).filter Odd, ‖U ζ a‖ := by
    rw [← Finset.sum_image (f := fun a => ‖U ζ a‖) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp ha
      exact hmaps H hH
    · intro a _ _
      exact norm_nonneg _
  have hstep3 : ∑ a ∈ (range (k + 1)).filter Odd, ‖U ζ a‖
      = ∑ a ∈ (range k).filter Odd, ‖U ζ a‖ := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hko
    · rw [Finset.sum_insert (by simp), U_k_eq_zero hζk, norm_zero, zero_add]
    · rfl
  exact hstep1.trans (hstep2.trans (le_of_eq hstep3))

/-! ### The standard root of unity and the reduction to a coprime pair -/

/-- The standard primitive `2k`-th root of unity `exp(π i / k)`. -/
noncomputable def zeta (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * k : ℕ) : ℂ))

lemma zeta_isPrimitiveRoot {k : ℕ} (hk : 0 < k) : IsPrimitiveRoot (zeta k) (2 * k) :=
  Complex.isPrimitiveRoot_exp (2 * k) (by omega)

lemma zeta_pow_gcd (g k' : ℕ) (hg : 0 < g) (hk' : 0 < k') : zeta (g * k') ^ g = zeta k' := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hk'' : (k' : ℂ) ≠ 0 := by exact_mod_cast hk'.ne'
  push_cast
  field_simp

lemma U_zeta_mul (g k' : ℕ) (hg : 0 < g) (hk' : 0 < k') (m : ℕ) :
    U (zeta (g * k')) (g * m) = U (zeta k') m := by
  unfold U
  rw [pow_mul, zeta_pow_gcd g k' hg hk']

/-- `C(k) = ∑_{a odd, a < k} |U(a)| = ∑_{a odd, a < k} cot(π a / (2k))`. -/
noncomputable def Cn (k : ℕ) : ℝ := ∑ a ∈ (range k).filter Odd, ‖U (zeta k) a‖

/-- The inner sum for `ν = g ν'`, `k = g k'` with `g` odd and `ν'` coprime to `2k'`
(Lemma 7 of the note: reduction to the modulus `k'`). -/
lemma norm_sum_Fodd_le_aux (g k' ν' : ℕ) (hg : Odd g) (hk' : 0 < k')
    (hcop : Nat.Coprime ν' (2 * k')) :
    ‖∑ H ∈ Ico (g * k') (2 * (g * k')), Fodd (zeta (g * k')) (g * ν') H‖ ≤ Cn k' := by
  have hgpos : 0 < g := hg.pos
  have hζ' := zeta_isPrimitiveRoot hk'
  have hF : ∀ H, Fodd (zeta (g * k')) (g * ν') H = Fodd (zeta k') ν' H := by
    intro H
    unfold Fodd
    rw [mul_assoc, U_zeta_mul g k' hgpos hk']
  rw [Finset.sum_congr rfl fun H _ => hF H]
  have hper : ∀ x, Fodd (zeta k') ν' (x + 2 * k') = Fodd (zeta k') ν' x :=
    Fodd_periodic hζ'.pow_eq_one ν'
  have hz : ∑ x ∈ range (2 * k'), Fodd (zeta k') ν' x = 0 := sum_range_Fodd hk' hζ' ν'
  obtain ⟨s, rfl⟩ := hg
  have e1 : (2 * s + 1) * k' = k' + s * (2 * k') := by ring
  have e2 : 2 * ((2 * s + 1) * k') = (k' + s * (2 * k')) + k' + s * (2 * k') := by ring
  rw [e2, e1]
  have hcons := Finset.sum_Ico_consecutive (Fodd (zeta k') ν')
    (Nat.le_add_right (k' + s * (2 * k')) k')
    (Nat.le_add_right (k' + s * (2 * k') + k') (s * (2 * k')))
  have hzero : ∑ H ∈ Ico (k' + s * (2 * k') + k') (k' + s * (2 * k') + k' + s * (2 * k')),
      Fodd (zeta k') ν' H = 0 :=
    sum_Ico_period_eq_zero _ (2 * k') hper hz s _
  rw [hzero, add_zero] at hcons
  rw [← hcons]
  have hshift := Finset.sum_Ico_add' (Fodd (zeta k') ν') k' (2 * k') (s * (2 * k'))
  have e3 : k' + s * (2 * k') + k' = 2 * k' + s * (2 * k') := by ring
  rw [e3, ← hshift]
  have hsame : ∑ x ∈ Ico k' (2 * k'), Fodd (zeta k') ν' (x + s * (2 * k'))
      = ∑ x ∈ Ico k' (2 * k'), Fodd (zeta k') ν' x :=
    Finset.sum_congr rfl fun x _ => periodic_mul _ _ hper s x
  rw [hsame]
  exact norm_sum_Fodd_le_of_coprime hk' hζ' ν' hcop

/-! ### Cotangents -/

/-- `|U(a)| = |cot(π a / (2k))|` for the standard root of unity. -/
lemma norm_U_zeta {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ‖U (zeta k) a‖ = |Real.cot (Real.pi * a / (2 * k))| := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpow : zeta k ^ a
      = Complex.exp (2 * Complex.I * ((Real.pi * a / (2 * k) : ℝ) : ℂ)) := by
    unfold zeta
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hcot := Complex.cot_eq_exp_ratio ((Real.pi * a / (2 * k) : ℝ) : ℂ)
  have hU : U (zeta k) a = Complex.I * Complex.cot ((Real.pi * a / (2 * k) : ℝ) : ℂ) := by
    unfold U
    rw [hpow, hcot]
    by_cases h1 : (1 : ℂ) - Complex.exp (2 * Complex.I * ((Real.pi * a / (2 * k) : ℝ) : ℂ)) = 0
    · rw [h1]; simp
    · field_simp
      ring
  rw [hU, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_cot, Complex.norm_real,
    Real.norm_eq_abs]

lemma cot_pos_of {y : ℝ} (h0 : 0 < y) (h1 : y < Real.pi / 2) : 0 < Real.cot y := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩)
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

lemma cot_le_inv {y : ℝ} (h0 : 0 < y) (h1 : y < Real.pi / 2) : Real.cot y ≤ 1 / y := by
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have htan : y < Real.tan y := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
  rw [Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsin h0]
  linarith

lemma cot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi / 2) :
    Real.cot y ≤ Real.cot x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hsy : 0 < Real.sin y :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc : Real.cos y ≤ Real.cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos]) hxy
  have hs : Real.sin x ≤ Real.sin y :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy.le hxy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsy hsx]
  exact mul_le_mul hc hs hsx.le hcx.le

lemma angle_lt {k a : ℕ} (hk : 0 < k) (hak : a < k) :
    Real.pi * a / (2 * k) < Real.pi / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have haR : (a : ℝ) < k := by exact_mod_cast hak
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_lt_mul_of_pos_left haR Real.pi_pos]

lemma norm_U_zeta_of_lt {k a : ℕ} (ha : 0 < a) (hak : a < k) :
    ‖U (zeta k) a‖ = Real.cot (Real.pi * a / (2 * k)) := by
  have hk : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  rw [norm_U_zeta hk, abs_of_pos]
  exact cot_pos_of (by positivity) (angle_lt hk hak)

lemma Cn_nonneg (k : ℕ) : 0 ≤ Cn k := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `C(k)` is the cotangent sum of the note: `C(k) = ∑_{a odd, a < k} cot(π a / (2k))`. -/
lemma Cn_eq_sum_cot (k : ℕ) :
    Cn k = ∑ a ∈ (range k).filter Odd, Real.cot (Real.pi * a / (2 * k)) := by
  unfold Cn
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_range] at ha
  exact norm_U_zeta_of_lt ha.2.pos ha.1

lemma Cn_mono {k' k : ℕ} (hk' : 0 < k') (hle : k' ≤ k) : Cn k' ≤ Cn k := by
  unfold Cn
  have h1 : ∑ a ∈ (range k').filter Odd, ‖U (zeta k') a‖
      ≤ ∑ a ∈ (range k').filter Odd, ‖U (zeta k) a‖ := by
    apply Finset.sum_le_sum
    intro a ha
    simp only [mem_filter, mem_range] at ha
    have ha0 : 0 < a := ha.2.pos
    have hak : a < k := lt_of_lt_of_le ha.1 hle
    rw [norm_U_zeta_of_lt ha0 ha.1, norm_U_zeta_of_lt ha0 hak]
    have hkR' : (0 : ℝ) < k' := by exact_mod_cast hk'
    have hkR : (k' : ℝ) ≤ k := by exact_mod_cast hle
    have hkpos : (0 : ℝ) < k := lt_of_lt_of_le hkR' hkR
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    apply cot_anti (by positivity) _ (angle_lt hk' ha.1)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : ∑ a ∈ (range k').filter Odd, ‖U (zeta k) a‖
      ≤ ∑ a ∈ (range k).filter Odd, ‖U (zeta k) a‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [mem_filter, mem_range] at ha ⊢
      exact ⟨lt_of_lt_of_le ha.1 hle, ha.2⟩
    · intro a _ _
      exact norm_nonneg _
  exact h1.trans h2

/-- The inner sum is bounded by `C(k)` for every odd `ν` (Lemma 7 of the note). -/
lemma norm_sum_Fodd_le (k : ℕ) (hk : 0 < k) (ν : ℕ) (hν : Odd ν) :
    ‖∑ H ∈ Ico k (2 * k), Fodd (zeta k) ν H‖ ≤ Cn k := by
  have hgpos : 0 < Nat.gcd ν k := Nat.gcd_pos_of_pos_right ν hk
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right ν k
  obtain ⟨ν', hν'⟩ := Nat.gcd_dvd_left ν k
  have hcop' : Nat.Coprime ν' k' := by
    have h := Nat.coprime_div_gcd_div_gcd hgpos
    rwa [Nat.div_eq_of_eq_mul_right hgpos hν', Nat.div_eq_of_eq_mul_right hgpos hk'] at h
  generalize Nat.gcd ν k = g at hgpos hk' hν'
  subst hk' hν'
  have hodd := Nat.odd_mul.mp hν
  have hk'pos : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h | h
    · rw [h, mul_zero] at hk; omega
    · exact h
  have hcop : Nat.Coprime ν' (2 * k') :=
    Nat.Coprime.mul_right (Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd.2)) hcop'
  exact (norm_sum_Fodd_le_aux g k' ν' hodd.1 hk'pos hcop).trans
    (Cn_mono hk'pos (Nat.le_mul_of_pos_left k' hgpos))

/-! ### The harmonic sum over odd numbers -/

lemma sum_inv_odd_le (n : ℕ) :
    ∑ t ∈ range (n + 1), (1 : ℝ) / (2 * t + 1) ≤ 1 + Real.log (2 * n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * ((n : ℝ) + 1) + 1 := by positivity
    have hlog : Real.log ((2 * n + 1) / (2 * ((n : ℝ) + 1) + 1))
        ≤ (2 * n + 1) / (2 * ((n : ℝ) + 1) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hpos.ne' hpos2.ne'] at hlog
    have hfrac : (2 * (n : ℝ) + 1) / (2 * ((n : ℝ) + 1) + 1) - 1
        = -(2 * (1 / (2 * ((n : ℝ) + 1) + 1))) := by
      field_simp
      ring
    rw [hfrac] at hlog
    linarith

lemma sum_inv_odd_filter_le (k : ℕ) (hk : 0 < k) :
    ∑ a ∈ (range k).filter Odd, (1 / (a : ℝ)) ≤ 1 + Real.log k / 2 := by
  have key : ∀ n : ℕ, ∑ a ∈ (range (2 * (n + 1))).filter Odd, (1 / (a : ℝ))
      ≤ 1 + Real.log (2 * n + 1) / 2 := by
    intro n
    rw [sum_filter_odd_range]
    refine le_trans (le_of_eq ?_) (sum_inv_odd_le n)
    exact Finset.sum_congr rfl fun t _ => by push_cast; rfl
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    refine (key n).trans ?_
    have hmono : Real.log (2 * n + 1) ≤ Real.log ((2 * (n + 1) : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      push_cast; linarith
    linarith
  · rw [Finset.range_add_one, Finset.filter_insert,
      if_neg (by rw [Nat.not_odd_iff_even]; exact even_two_mul m)]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      refine (key n).trans ?_
      have hmono : Real.log (2 * n + 1) ≤ Real.log ((2 * (n + 1) + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        push_cast; linarith
      linarith

/-- `C(k) ≤ (k/π)(log k + 2)`. -/
lemma Cn_le {k : ℕ} (hk : 0 < k) : Cn k ≤ k / Real.pi * (Real.log k + 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hterm : ∀ a ∈ (range k).filter Odd,
      ‖U (zeta k) a‖ ≤ 2 * k / Real.pi * (1 / (a : ℝ)) := by
    intro a ha
    simp only [mem_filter, mem_range] at ha
    have ha0 : 0 < a := ha.2.pos
    have haR : (0 : ℝ) < a := by exact_mod_cast ha0
    rw [norm_U_zeta_of_lt ha0 ha.1]
    refine (cot_le_inv (by positivity) (angle_lt hk ha.1)).trans (le_of_eq ?_)
    field_simp
  have hsum : Cn k ≤ 2 * k / Real.pi * ∑ a ∈ (range k).filter Odd, (1 / (a : ℝ)) := by
    unfold Cn
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hharm := sum_inv_odd_filter_le k hk
  have hcoef : (0 : ℝ) ≤ 2 * k / Real.pi := by positivity
  calc Cn k ≤ 2 * k / Real.pi * ∑ a ∈ (range k).filter Odd, (1 / (a : ℝ)) := hsum
    _ ≤ 2 * k / Real.pi * (1 + Real.log k / 2) := mul_le_mul_of_nonneg_left hharm hcoef
    _ = k / Real.pi * (Real.log k + 2) := by ring

/-! ### The bound for `A(k)` -/

/-- `k A(k) = ∑_{ν odd, ν < 2k} U(ν) ∑_{H odd, k ≤ H < 2k} U(ν H)`. -/
lemma k_mul_A {k : ℕ} (hk : 0 < k) :
    (k : ℂ) * (A k : ℂ) = ∑ ν ∈ (range (2 * k)).filter Odd,
      U (zeta k) ν * ∑ H ∈ Ico k (2 * k), Fodd (zeta k) ν H := by
  have hζ := zeta_isPrimitiveRoot hk
  have hζk := zeta_pow_k hk hζ
  unfold A
  push_cast
  rw [Finset.mul_sum]
  have h1 : ∀ h ∈ (Ico 1 k).filter (fun h => ¬ Even (h + k)), (k : ℂ) * (S' h k : ℂ)
      = ∑ ν ∈ (range (2 * k)).filter Odd, U (zeta k) ν * U (zeta k) (ν * (h + k)) := by
    intro h hh
    exact k_mul_S' hk hζ h (Finset.mem_filter.mp hh).2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hνodd : Odd ν := (Finset.mem_filter.mp hν).2
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  have h2 : ∀ h ∈ Ico 1 k, (if ¬ Even (h + k) then U (zeta k) (ν * (h + k)) else 0)
      = Fodd (zeta k) ν (h + k) := by
    intro h _
    unfold Fodd
    simp only [Nat.not_even_iff_odd]
  rw [Finset.sum_congr rfl h2, Finset.sum_Ico_add' (Fodd (zeta k) ν) 1 k k]
  have h0 : Fodd (zeta k) ν k = 0 := by
    unfold Fodd
    split_ifs with hko
    · unfold U
      rw [mul_comm, pow_mul, hζk, hνodd.neg_one_pow]; simp
    · rfl
  rw [show 2 * k = k + k by ring, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + k),
    h0, zero_add, add_comm 1 k]

lemma sum_norm_U_le {k : ℕ} (hk : 0 < k) :
    ∑ ν ∈ (range (2 * k)).filter Odd, ‖U (zeta k) ν‖ ≤ 2 * Cn k := by
  have hζ := zeta_isPrimitiveRoot hk
  have hζ0 : zeta k ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 := hζ.pow_eq_one
  have hζk := zeta_pow_k hk hζ
  rw [← Finset.sum_filter_add_sum_filter_not ((range (2 * k)).filter Odd) (fun ν => ν < k)]
  have h1 : ∑ ν ∈ ((range (2 * k)).filter Odd).filter (fun ν => ν < k), ‖U (zeta k) ν‖
      = Cn k := by
    unfold Cn
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ν
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, h1⟩
  have h2 : ∑ ν ∈ ((range (2 * k)).filter Odd).filter (fun ν => ¬ ν < k), ‖U (zeta k) ν‖
      ≤ Cn k := by
    have hrefl : ∑ ν ∈ ((range (2 * k)).filter Odd).filter (fun ν => ¬ ν < k), ‖U (zeta k) ν‖
        = ∑ a ∈ (range (k + 1)).filter Odd, ‖U (zeta k) a‖ := by
      refine Finset.sum_nbij' (fun ν => 2 * k - ν) (fun a => 2 * k - a) ?_ ?_ ?_ ?_ ?_
      · intro ν hν
        simp only [mem_filter, mem_range, Nat.odd_iff] at hν ⊢
        omega
      · intro a ha
        simp only [mem_filter, mem_range, Nat.odd_iff] at ha ⊢
        omega
      · intro ν hν
        simp only [mem_filter, mem_range, Nat.odd_iff] at hν
        show 2 * k - (2 * k - ν) = ν
        omega
      · intro a ha
        simp only [mem_filter, mem_range, Nat.odd_iff] at ha
        show 2 * k - (2 * k - a) = a
        omega
      · intro ν hν
        simp only [mem_filter, mem_range] at hν
        show ‖U (zeta k) ν‖ = ‖U (zeta k) (2 * k - ν)‖
        rw [norm_U_reflect hζ0 hζ1 ν (by omega)]
    rw [hrefl, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hko
    · rw [Finset.sum_insert (by simp), U_k_eq_zero hζk, norm_zero, zero_add]
      exact le_of_eq rfl
    · exact le_of_eq rfl
  linarith

/-- **Theorem 8 of the note, first inequality**: `|A(k)| ≤ (2/k) C(k)^2`. -/
theorem abs_A_le (k : ℕ) (hk : 0 < k) : |(A k : ℝ)| ≤ 2 / k * Cn k ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCn : 0 ≤ Cn k := Cn_nonneg k
  have hnorm : (k : ℝ) * |(A k : ℝ)| = ‖(k : ℂ) * (A k : ℂ)‖ := by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  have hbound : ‖(k : ℂ) * (A k : ℂ)‖ ≤ 2 * Cn k ^ 2 := by
    rw [k_mul_A hk]
    calc ‖∑ ν ∈ (range (2 * k)).filter Odd,
            U (zeta k) ν * ∑ H ∈ Ico k (2 * k), Fodd (zeta k) ν H‖
        ≤ ∑ ν ∈ (range (2 * k)).filter Odd,
            ‖U (zeta k) ν * ∑ H ∈ Ico k (2 * k), Fodd (zeta k) ν H‖ := norm_sum_le _ _
      _ ≤ ∑ ν ∈ (range (2 * k)).filter Odd, ‖U (zeta k) ν‖ * Cn k := by
          apply Finset.sum_le_sum
          intro ν hν
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_sum_Fodd_le k hk ν (Finset.mem_filter.mp hν).2) (norm_nonneg _)
      _ = (∑ ν ∈ (range (2 * k)).filter Odd, ‖U (zeta k) ν‖) * Cn k := by
          rw [Finset.sum_mul]
      _ ≤ (2 * Cn k) * Cn k := mul_le_mul_of_nonneg_right (sum_norm_U_le hk) hCn
      _ = 2 * Cn k ^ 2 := by ring
  rw [← hnorm] at hbound
  rw [div_mul_eq_mul_div, le_div_iff₀ hkR]
  linarith

/-- **Theorem 8 of the note**: `|A(k)| ≤ (2/π²) k (log k + 2)²`. -/
theorem abs_A_le_log (k : ℕ) (hk : 0 < k) :
    |(A k : ℝ)| ≤ 2 / Real.pi ^ 2 * k * (Real.log k + 2) ^ 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCn0 : 0 ≤ Cn k := Cn_nonneg k
  have hCn := Cn_le hk
  have hsq : Cn k ^ 2 ≤ (k / Real.pi * (Real.log k + 2)) ^ 2 := pow_le_pow_left₀ hCn0 hCn 2
  have hcoef : (0 : ℝ) ≤ 2 / k := by positivity
  calc |(A k : ℝ)| ≤ 2 / k * Cn k ^ 2 := abs_A_le k hk
    _ ≤ 2 / k * (k / Real.pi * (Real.log k + 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq hcoef
    _ = 2 / Real.pi ^ 2 * k * (Real.log k + 2) ^ 2 := by
        field_simp

/-- For an odd prime `p` this is Fraser's elementary bound for `S(p)`. -/
theorem abs_S_prime_le (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    |(S p : ℝ)| ≤ 2 / Real.pi ^ 2 * p * (Real.log p + 2) ^ 2 := by
  rw [← A_prime p hp hodd]
  exact abs_A_le_log p hp.pos

/-! ### Pillai's function: divisor sum, multiplicativity, prime powers -/

lemma pillai_eq_range (k : ℕ) (hk : 0 < k) : pillai k = ∑ i ∈ range k, Nat.gcd k i := by
  unfold pillai
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega : 1 ≤ k),
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk, Nat.gcd_self, Nat.gcd_zero_right,
    add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Nat.gcd_comm i k

/-- `P(k) = ∑_{d ∣ k} d φ(k/d)`. -/
lemma pillai_eq_sum_divisors (k : ℕ) (hk : 0 < k) :
    pillai k = ∑ d ∈ k.divisors, d * Nat.totient (k / d) := by
  rw [pillai_eq_range k hk]
  have hmaps : ∀ i ∈ range k, Nat.gcd k i ∈ k.divisors := fun i _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left k i, hk.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : d ∣ k := (Nat.mem_divisors.mp hd).1
  rw [Nat.totient_div_of_dvd hdk, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_one]
  exact (Finset.mem_filter.mp hi).2

/-- Euler's totient as an arithmetic function. -/
def totientAF : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩

lemma totientAF_isMultiplicative : totientAF.IsMultiplicative :=
  ⟨Nat.totient_one, fun {_ _} h => Nat.totient_mul h⟩

lemma pillai_eq_conv (k : ℕ) (hk : 0 < k) :
    pillai k = (ArithmeticFunction.id * totientAF) k := by
  rw [pillai_eq_sum_divisors k hk, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.id a * totientAF b)]
  rfl

/-- Pillai's function is multiplicative. -/
lemma pillai_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) :
    pillai (m * n) = pillai m * pillai n := by
  rw [pillai_eq_conv _ (Nat.mul_pos hm hn), pillai_eq_conv _ hm, pillai_eq_conv _ hn]
  exact (ArithmeticFunction.isMultiplicative_id.mul totientAF_isMultiplicative).map_mul_of_coprime h

/-- `P(p^a) = p^a (1 + a (1 - 1/p))`, written without division. -/
lemma pillai_prime_pow (p a : ℕ) (hp : p.Prime) :
    pillai (p ^ a) * p = p ^ a * (p + a * (p - 1)) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    have h1 : pillai 1 = 1 := by simp [pillai]
    simp [h1]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hpos : 0 < p ^ (b + 1) := pow_pos hp.pos _
  rw [pillai_eq_sum_divisors _ hpos, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ]
  have hlast : p ^ (b + 1) * Nat.totient (p ^ (b + 1) / p ^ (b + 1)) = p ^ (b + 1) := by
    rw [Nat.div_self hpos, Nat.totient_one, mul_one]
  have hterm : ∀ x ∈ range (b + 1),
      p ^ x * Nat.totient (p ^ (b + 1) / p ^ x) = p ^ b * (p - 1) := by
    intro x hx
    have hx' : x ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [Nat.pow_div (by omega) hp.pos, show b + 1 - x = (b - x) + 1 by omega,
      Nat.totient_prime_pow_succ hp, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hx']
  rw [hlast, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! ### Consequences for `S(k)` -/

/-- **Corollary 9(a) of the note**: with `e = v₂(k)`,
`|(e + 2) S(k) - ((e + 2)(k - 1) + [k odd] - P(k))| ≤ (e + 2) (2/π²) k (log k + 2)²`. -/
theorem abs_S_sub_le (k : ℕ) (hk : 0 < k) :
    |((padicValNat 2 k : ℝ) + 2) * (S k : ℝ)
        - (((padicValNat 2 k : ℝ) + 2) * ((k : ℝ) - 1) + (if Odd k then 1 else 0)
            - (pillai k : ℝ))|
      ≤ ((padicValNat 2 k : ℝ) + 2) * (2 / Real.pi ^ 2 * k * (Real.log k + 2) ^ 2) := by
  have hA := abs_A_le_log k hk
  have hB : ((padicValNat 2 k : ℝ) + 2) * (B k : ℝ)
      = ((padicValNat 2 k : ℝ) + 2) * ((k : ℝ) - 1) + (if Odd k then 1 else 0)
        - (pillai k : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (B_closed_form k hk)
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one, Int.cast_zero, Int.cast_ite] at h
    exact h
  have he : (0 : ℝ) < (padicValNat 2 k : ℝ) + 2 := by positivity
  have hS : (S k : ℝ) = A k + B k := by rw [S_eq_A_add_B]; push_cast; ring
  have hexpr : ((padicValNat 2 k : ℝ) + 2) * (S k : ℝ)
      - (((padicValNat 2 k : ℝ) + 2) * ((k : ℝ) - 1) + (if Odd k then 1 else 0)
          - (pillai k : ℝ))
      = ((padicValNat 2 k : ℝ) + 2) * (A k : ℝ) := by
    rw [hS, mul_add, hB]; ring
  rw [hexpr, abs_mul, abs_of_pos he]
  exact mul_le_mul_of_nonneg_left hA he.le

/-- A sufficient condition for `S(k) < 0` (Corollary 9(a) of the note). -/
theorem S_neg_of_pillai_ge (k : ℕ) (hk : 0 < k)
    (h : ((padicValNat 2 k : ℝ) + 2) * (k + 2 / Real.pi ^ 2 * k * (Real.log k + 2) ^ 2)
      ≤ pillai k) : S k < 0 := by
  have hab := abs_S_sub_le k hk
  have hle := (abs_le.mp hab).2
  have hv : (0 : ℝ) ≤ (padicValNat 2 k : ℝ) := Nat.cast_nonneg _
  have hodd : (if Odd k then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have key : ((padicValNat 2 k : ℝ) + 2) * (S k : ℝ) < 0 := by linarith
  have hS : (S k : ℝ) < 0 := by
    rcases lt_or_ge (S k : ℝ) 0 with hlt | hge
    · exact hlt
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ (padicValNat 2 k : ℝ) + 2) hge
      linarith
  exact_mod_cast hS

lemma pillai_3234846615 : pillai 3234846615 = 961874038125 := by
  have p3 : pillai 3 = 5 := by have := pillai_prime 3 (by norm_num); omega
  have p5 : pillai 5 = 9 := by have := pillai_prime 5 (by norm_num); omega
  have p7 : pillai 7 = 13 := by have := pillai_prime 7 (by norm_num); omega
  have p11 : pillai 11 = 21 := by have := pillai_prime 11 (by norm_num); omega
  have p13 : pillai 13 = 25 := by have := pillai_prime 13 (by norm_num); omega
  have p17 : pillai 17 = 33 := by have := pillai_prime 17 (by norm_num); omega
  have p19 : pillai 19 = 37 := by have := pillai_prime 19 (by norm_num); omega
  have p23 : pillai 23 = 45 := by have := pillai_prime 23 (by norm_num); omega
  have p29 : pillai 29 = 57 := by have := pillai_prime 29 (by norm_num); omega
  have q1 : pillai 15 = 45 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
      pillai_mul (m := 3) (n := 5) (by norm_num) (by norm_num) (by norm_num), p3, p5]
  have q2 : pillai 105 = 585 := by
    rw [show (105 : ℕ) = 15 * 7 by norm_num,
      pillai_mul (m := 15) (n := 7) (by norm_num) (by norm_num) (by norm_num), q1, p7]
  have q3 : pillai 1155 = 12285 := by
    rw [show (1155 : ℕ) = 105 * 11 by norm_num,
      pillai_mul (m := 105) (n := 11) (by norm_num) (by norm_num) (by norm_num), q2, p11]
  have q4 : pillai 15015 = 307125 := by
    rw [show (15015 : ℕ) = 1155 * 13 by norm_num,
      pillai_mul (m := 1155) (n := 13) (by norm_num) (by norm_num) (by norm_num), q3, p13]
  have q5 : pillai 255255 = 10135125 := by
    rw [show (255255 : ℕ) = 15015 * 17 by norm_num,
      pillai_mul (m := 15015) (n := 17) (by norm_num) (by norm_num) (by norm_num), q4, p17]
  have q6 : pillai 4849845 = 374999625 := by
    rw [show (4849845 : ℕ) = 255255 * 19 by norm_num,
      pillai_mul (m := 255255) (n := 19) (by norm_num) (by norm_num) (by norm_num), q5, p19]
  have q7 : pillai 111546435 = 16874983125 := by
    rw [show (111546435 : ℕ) = 4849845 * 23 by norm_num,
      pillai_mul (m := 4849845) (n := 23) (by norm_num) (by norm_num) (by norm_num), q6, p23]
  rw [show (3234846615 : ℕ) = 111546435 * 29 by norm_num,
    pillai_mul (m := 111546435) (n := 29) (by norm_num) (by norm_num) (by norm_num), q7, p29]

/-- **Corollary 9(b) of the note, first case**: `S(3·5·7·11·13·17·19·23·29) < 0`. -/
theorem S_neg_3234846615 : S 3234846615 < 0 := by
  apply S_neg_of_pillai_ge _ (by norm_num)
  have hv : padicValNat 2 3234846615 = 0 := padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [hv, pillai_3234846615]
  push_cast
  have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlog : Real.log (3234846615 : ℝ) ≤ 22.19 := by
    have h1 : Real.log (3234846615 : ℝ) ≤ Real.log ((2 : ℝ) ^ 32) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h1
    linarith
  have hlog0 : 0 ≤ Real.log (3234846615 : ℝ) := Real.log_nonneg (by norm_num)
  have hsq : (Real.log (3234846615 : ℝ) + 2) ^ 2 ≤ 585.2 := by nlinarith
  have hinv : 2 / Real.pi ^ 2 ≤ 2 / 9 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi
  have hprod : 2 / Real.pi ^ 2 * 3234846615 * (Real.log (3234846615 : ℝ) + 2) ^ 2
      ≤ 2 / 9 * 3234846615 * 585.2 := by
    gcongr
  norm_num at hprod ⊢
  linarith

lemma pillai_105_pow (a : ℕ) :
    pillai (105 ^ a) * 105 = 105 ^ a * ((3 + a * 2) * (5 + a * 4) * (7 + a * 6)) := by
  have h3 : pillai (3 ^ a) * 3 = 3 ^ a * (3 + a * 2) := pillai_prime_pow 3 a (by norm_num)
  have h5 : pillai (5 ^ a) * 5 = 5 ^ a * (5 + a * 4) := pillai_prime_pow 5 a (by norm_num)
  have h7 : pillai (7 ^ a) * 7 = 7 ^ a * (7 + a * 6) := pillai_prime_pow 7 a (by norm_num)
  have e : (105 : ℕ) ^ a = 3 ^ a * 5 ^ a * 7 ^ a := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have c35 : Nat.Coprime (3 ^ a) (5 ^ a) := Nat.Coprime.pow a a (by norm_num)
  have c357 : Nat.Coprime (3 ^ a * 5 ^ a) (7 ^ a) := by
    rw [← mul_pow]
    exact Nat.Coprime.pow a a (by norm_num)
  have hmul : pillai (105 ^ a) = pillai (3 ^ a) * pillai (5 ^ a) * pillai (7 ^ a) := by
    rw [e, pillai_mul (m := 3 ^ a * 5 ^ a) (n := 7 ^ a) (by positivity) (by positivity) c357,
      pillai_mul (m := 3 ^ a) (n := 5 ^ a) (by positivity) (by positivity) c35]
  have hre : pillai (3 ^ a) * pillai (5 ^ a) * pillai (7 ^ a) * 105
      = (pillai (3 ^ a) * 3) * (pillai (5 ^ a) * 5) * (pillai (7 ^ a) * 7) := by ring
  rw [hmul, hre, h3, h5, h7, e]
  ring

/-- `S(105^a) < -N · 105^a` for `a = 30 + N`. -/
theorem S_lt_neg_mul (N : ℕ) :
    S (105 ^ (30 + N)) < -(N : ℤ) * ((105 ^ (30 + N) : ℕ) : ℤ) := by
  set a : ℕ := 30 + N with ha
  have hkpos : 0 < 105 ^ a := by positivity
  obtain ⟨m, hm⟩ : Odd (105 ^ a) := Odd.pow (by decide)
  have h2S := two_mul_S_odd m (105 ^ a) hm
  have hA := abs_A_le_log (105 ^ a) hkpos
  push_cast at hA
  rw [Real.log_pow] at hA
  have hP := pillai_105_pow a
  have hkR : (0 : ℝ) < (105 : ℝ) ^ a := by positivity
  have h2S' : 2 * (S (105 ^ a) : ℝ)
      = 2 * (A (105 ^ a) : ℝ) + 2 * (105 : ℝ) ^ a - 1 - (pillai (105 ^ a) : ℝ) := by
    exact_mod_cast h2S
  have hP' : (pillai (105 ^ a) : ℝ) * 105
      = (105 : ℝ) ^ a * ((3 + a * 2) * (5 + a * 4) * (7 + a * 6)) := by
    exact_mod_cast hP
  have hpi : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hlog105 : Real.log (105 : ℝ) ≤ 5 := by
    have h1 : Real.log (105 : ℝ) ≤ Real.log ((2 : ℝ) ^ 7) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    norm_num at h1
    linarith
  have hlog0 : 0 ≤ Real.log (105 : ℝ) := Real.log_nonneg (by norm_num)
  have haR : (30 : ℝ) ≤ a := by exact_mod_cast (show 30 ≤ a by omega)
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hNR : (N : ℝ) = a - 30 := by rw [ha]; push_cast; ring
  have hAle : (A (105 ^ a) : ℝ) ≤ 2 / 9 * (105 : ℝ) ^ a * (5 * a + 2) ^ 2 := by
    refine le_trans (le_abs_self _) (hA.trans ?_)
    have hl1 : (a : ℝ) * Real.log 105 + 2 ≤ 5 * a + 2 := by nlinarith
    have hl0 : 0 ≤ (a : ℝ) * Real.log 105 + 2 := by positivity
    have hsq : ((a : ℝ) * Real.log 105 + 2) ^ 2 ≤ (5 * a + 2) ^ 2 := pow_le_pow_left₀ hl0 hl1 2
    have hinv : 2 / Real.pi ^ 2 ≤ 2 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi
    calc 2 / Real.pi ^ 2 * (105 : ℝ) ^ a * ((a : ℝ) * Real.log 105 + 2) ^ 2
        ≤ 2 / 9 * (105 : ℝ) ^ a * ((a : ℝ) * Real.log 105 + 2) ^ 2 := by gcongr
      _ ≤ 2 / 9 * (105 : ℝ) ^ a * (5 * a + 2) ^ 2 := by gcongr
  have hpoly : 105 * (2 + 2 * ((a : ℝ) - 30)) + 140 / 3 * (5 * (a : ℝ) + 2) ^ 2
      < (3 + a * 2) * (5 + a * 4) * (7 + a * 6) := by
    nlinarith [mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.mpr haR),
      mul_nonneg ha0 (sub_nonneg.mpr haR)]
  have key : (S (105 ^ a) : ℝ) < -(N : ℝ) * (105 : ℝ) ^ a := by
    rw [hNR]
    have hprod := mul_pos hkR (sub_pos.mpr hpoly)
    nlinarith
  exact_mod_cast key

/-- **`S(k)/k` is unbounded below**: for every `N` there is `k ≥ 1` with `S(k) < -N k`.
This settles the remark of Berndt, Bhat, Meyer, Xie and Zaharescu on negative values. -/
theorem S_div_unbounded_below (N : ℕ) : ∃ k : ℕ, 0 < k ∧ S k < -(N : ℤ) * (k : ℤ) :=
  ⟨105 ^ (30 + N), by positivity, S_lt_neg_mul N⟩

end ThetaSum
