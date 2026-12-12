/-
The split identity for the theta-function sum S(k), formalized in Lean 4 with Mathlib.

Companion to the working note "The theta-function sum S(k) at composite k"
(Surjyendu Ray, with Claude), Theorem 3 and Lemma 4.  11 December 2026.
Checked with Lean 4.33.1 and the Mathlib revision pinned by google-deepmind/formal-conjectures
at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.  The file imports Mathlib only.
-/
import Mathlib

/-!
# The split identity for the arithmetic sum `S(k)`

For `k ≥ 1` let `S'(h, k) = ∑_{j=1}^{k-1} (-1)^(j + 1 + ⌊hj/k⌋)` (a Hardy sum) and
`S(k) = ∑_{h=1}^{k-1} S'(h, k)`, the sum studied by Berndt, Bhat, Meyer, Xie and Zaharescu
(Results Math. 81 (2026), Paper No. 25, arXiv:2501.03234).  The definitions `S'` and `S` below are
copied verbatim from `FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean`.

Write `S(k) = A(k) + B(k)`, where `B(k)` collects the `h` with `h + k` even and `A(k)` those with
`h + k` odd, and let `P(k) = ∑_{i=1}^{k} gcd(i, k)` be Pillai's gcd-sum function.

## Main results

* `ThetaSum.S'_of_even`: if `h + k` is even, then
  `S'(h, k) = 1 + gcd(h, k) - 2 gcd((h + k)/2, k)`.  No coprimality is assumed.
* `ThetaSum.two_mul_B_odd`: for odd `k`, `2 B(k) = 2k - 1 - P(k)`.
* `ThetaSum.B_even`: for even `k`, `B(k) = k - 1 + 2 P(k/2) - P(k)`.
* `ThetaSum.B_closed_form`: for every `k ≥ 1`, with `e = v₂(k)`,
  `(e + 2) B(k) = (e + 2)(k - 1) + [k odd] - P(k)`,
  that is, `B(k) = k - 1 + [k odd]/2 - P(k)/(v₂(k) + 2)`.
* `ThetaSum.S'_mul_of_odd`: `S'(g r, g q) = S'(r, q)` when `g` and `r + q` are odd.
* `ThetaSum.A_eq_sum_odd_divisors`: `A(k) = ∑_{g ∣ k, g odd} S*(k/g)`, where
  `S*(n) = ∑_{h < n, gcd(h, n) = 1} S'(h, n)` is the primitive sum.
* `ThetaSum.split`: the two statements combined,
  `(e + 2) S(k) = (e + 2) (∑_{g ∣ k, g odd} S*(k/g) + k - 1) + [k odd] - P(k)`.
* `ThetaSum.B_prime`, `ThetaSum.A_prime`: for an odd prime `p`, `B(p) = 0` and `A(p) = S(p)`.

## Method

`j + ⌊hj/k⌋ = ⌊(h + k) j / k⌋` and `(-1)^n = 1 - 2n + 4⌊n/2⌋` turn `S'(h, k)` into two floor
sums, and `2 ∑_{j=1}^{k-1} ⌊aj/k⌋ = (a - 1)(k - 1) + gcd(a, k) - 1` (`ThetaSum.floor_sum`)
evaluates them when `h + k` is even.  The sums over `h` are then gcd sums, which are evaluated by
the symmetry `gcd(k - c, k) = gcd(c, k)`.  The passage to the 2-adic form uses
`P(2n) = 3 P(n)` for odd `n` and `P(2n) = 4 P(n) - 4 P(n/2)` for even `n`.
-/

namespace ThetaSum

open Finset

/-! ### Definitions -/

/-- The Hardy sum `S(h, k) = ∑_{j=1}^{k-1} (-1)^(j + 1 + ⌊hj/k⌋)`.
Same definition as `Arxiv.«2501.03234».S'` in formal-conjectures. -/
def S' (h k : ℕ) : ℤ := ∑ j ∈ Finset.Ico 1 k, (-1 : ℤ) ^ (j + 1 + ⌊(h * j : ℚ) / k⌋₊)

/-- `S(k) = ∑_{h=1}^{k-1} S(h, k)`.  Same definition as `Arxiv.«2501.03234».S`. -/
def S (k : ℕ) : ℤ := ∑ h ∈ Finset.Ico 1 k, S' h k

/-- The part of `S(k)` with `h + k` even. -/
def B (k : ℕ) : ℤ := ∑ h ∈ (Finset.Ico 1 k).filter (fun h => Even (h + k)), S' h k

/-- The part of `S(k)` with `h + k` odd. -/
def A (k : ℕ) : ℤ := ∑ h ∈ (Finset.Ico 1 k).filter (fun h => ¬ Even (h + k)), S' h k

/-- The primitive sum `S*(k)`: the sum of `S(h, k)` over the reduced residues `h`. -/
def Sstar (k : ℕ) : ℤ := ∑ h ∈ (Finset.Ico 1 k).filter (fun h => Nat.Coprime h k), S' h k

/-- Pillai's gcd-sum function `P(k) = ∑_{i=1}^{k} gcd(i, k)`. -/
def pillai (k : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 k, Nat.gcd i k

/-- The first values of `S`, as in Table 1 of the source (and `S_fst_10` in formal-conjectures). -/
example : List.map S (List.range 10) = [0, 0, 1, 2, 5, 4, 7, 10, 11, 8] := by
  unfold S S'
  decide +kernel

/-! ### The pointwise formula for `h + k` even -/

/-- `S(k) = A(k) + B(k)`. -/
theorem S_eq_A_add_B (k : ℕ) : S k = A k + B k := by
  unfold S A B
  rw [add_comm]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The floor in `S'` is a natural-number division. -/
lemma S'_eq (h k : ℕ) : S' h k = ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k) := by
  unfold S'
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

/-- `(-1)^n = 1 - 2n + 4⌊n/2⌋`. -/
lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 - 2 * (n : ℤ) + 4 * ((n / 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have h2 : 2 * m / 2 = m := by omega
    rw [h1, h2]; push_cast; ring
  · have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]; push_cast; ring

/-- `⌊aj/k⌋ + ⌊a(k-j)/k⌋ = a - 1 + [k ∣ aj]` for `0 < j < k`, written without subtraction. -/
lemma floor_pair (a k j : ℕ) (hjk : j < k) :
    a * j / k + a * (k - j) / k + 1 = a + if k ∣ a * j then 1 else 0 := by
  have hk : 0 < k := by omega
  have hsplit : a * (k - j) + a * j = a * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjk.le]
  have hcomm : k * a = a * k := mul_comm k a
  have hdm : k * (a * j / k) + a * j % k = a * j := Nat.div_add_mod (a * j) k
  have hmod : a * j % k < k := Nat.mod_lt _ hk
  split_ifs with hd
  · have hv : a * j % k = 0 := Nat.mod_eq_zero_of_dvd hd
    have hu : a * j / k ≤ a := by
      refine Nat.le_of_mul_le_mul_left (c := k) ?_ hk
      omega
    have hy : a * (k - j) = k * (a - a * j / k) := by
      rw [Nat.mul_sub k a (a * j / k)]; omega
    rw [hy, Nat.mul_div_cancel_left _ hk]
    omega
  · have hv : 0 < a * j % k := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    have hu : a * j / k < a := by
      refine Nat.lt_of_mul_lt_mul_left (a := k) ?_
      omega
    have hy : a * (k - j) = (k - a * j % k) + k * (a - a * j / k - 1) := by
      have e1 : k * (a - a * j / k - 1) = k * a - k * (a * j / k) - k := by
        rw [Nat.mul_sub k (a - a * j / k) 1, Nat.mul_sub k a (a * j / k), mul_one]
      have e2 : k * (a * j / k) + k ≤ k * a :=
        calc k * (a * j / k) + k = k * (a * j / k + 1) := by ring
          _ ≤ k * a := Nat.mul_le_mul_left k hu
      omega
    rw [hy, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (show k - a * j % k < k by omega)]
    omega

/-- There are `gcd(a, k) - 1` values `j` in `[1, k-1]` with `k ∣ aj`. -/
lemma card_dvd (a k : ℕ) (hk : 0 < k) :
    ((Ico 1 k).filter (fun j => k ∣ a * j)).card + 1 = Nat.gcd a k := by
  have hgpos : 0 < Nat.gcd a k := Nat.gcd_pos_of_pos_right a hk
  have hcop : Nat.Coprime (a / Nat.gcd a k) (k / Nat.gcd a k) := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right a k
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a k
  generalize Nat.gcd a k = g at *
  subst hq
  subst ha'
  rw [Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos] at hcop
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at hk
    · exact h
  have hiff : ∀ j, g * q ∣ g * a' * j ↔ q ∣ j := by
    intro j
    rw [mul_assoc, Nat.mul_dvd_mul_iff_left hgpos]
    exact hcop.symm.dvd_mul_left
  have hfil : (Ico 1 (g * q)).filter (fun j => g * q ∣ g * a' * j)
      = (Ioc 0 (g * q - 1)).filter (fun j => q ∣ j) := by
    ext j
    simp only [mem_filter, mem_Ico, mem_Ioc, hiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
  rw [hfil, Nat.Ioc_filter_dvd_card_eq_div]
  have hdecomp : g * q - 1 = (q - 1) + q * (g - 1) := by
    have e : q * (g - 1) = q * g - q := by rw [Nat.mul_sub q g 1, mul_one]
    have e' : q * g = g * q := mul_comm q g
    have e'' : q ≤ q * g := Nat.le_mul_of_pos_right q hgpos
    omega
  rw [hdecomp, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt (show q - 1 < q by omega)]
  omega

/-- The classical floor sum: `2 ∑_{j=1}^{k-1} ⌊aj/k⌋ = (a - 1)(k - 1) + gcd(a, k) - 1`,
written without subtraction. -/
lemma floor_sum (a k : ℕ) (hk : 0 < k) :
    2 * ∑ j ∈ Ico 1 k, a * j / k + k = a * (k - 1) + Nat.gcd a k := by
  have hrefl : ∑ j ∈ Ico 1 k, a * (k - j) / k = ∑ j ∈ Ico 1 k, a * j / k := by
    have h := Finset.sum_Ico_reflect (fun j => a * j / k) 1 (m := k) (n := k) (Nat.le_succ k)
    simpa using h
  have hpair : ∑ j ∈ Ico 1 k, (a * j / k + a * (k - j) / k + 1)
      = ∑ j ∈ Ico 1 k, (a + if k ∣ a * j then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => floor_pair a k j (Finset.mem_Ico.mp hj).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl,
    ← Finset.card_filter] at hpair
  simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hpair
  have hc := card_dvd a k hk
  have hcomm : (k - 1) * a = a * (k - 1) := mul_comm _ _
  omega

/-- If `h + k` is even, then `S'(h, k) = 1 + gcd(h, k) - 2 gcd((h + k)/2, k)`. -/
theorem S'_of_even (h k : ℕ) (hk : 0 < k) (he : Even (h + k)) :
    S' h k = 1 + (Nat.gcd h k : ℤ) - 2 * (Nat.gcd ((h + k) / 2) k : ℤ) := by
  obtain ⟨c, hc⟩ := he
  have hc2 : (h + k) / 2 = c := by omega
  have h2c : 2 * c = h + k := by omega
  rw [S'_eq, hc2]
  have hterm : ∀ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + 1 + h * j / k)
      = -1 + 2 * ((2 * c * j / k : ℕ) : ℤ) - 4 * ((c * j / k : ℕ) : ℤ) := by
    intro j _
    have e1 : 2 * c * j / k = h * j / k + j := by
      rw [h2c, Nat.add_mul, Nat.add_mul_div_left _ _ hk]
    have e2 : 2 * c * j / k / 2 = c * j / k := by
      rw [Nat.div_div_eq_div_mul, mul_comm k 2, mul_assoc 2 c j,
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    have e3 : j + 1 + h * j / k = 2 * c * j / k + 1 := by omega
    rw [e3, pow_succ, neg_one_pow_eq, e2]; ring
  have hsum : ∑ j ∈ Ico 1 k, (-1 + 2 * ((2 * c * j / k : ℕ) : ℤ) - 4 * ((c * j / k : ℕ) : ℤ))
      = -((k : ℤ) - 1) + 2 * ((∑ j ∈ Ico 1 k, 2 * c * j / k : ℕ) : ℤ)
          - 4 * ((∑ j ∈ Ico 1 k, c * j / k : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Nat.cast_sum, Nat.cast_sum]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
    ring
  rw [Finset.sum_congr rfl hterm, hsum]
  have f1 := floor_sum (2 * c) k hk
  have f2 := floor_sum c k hk
  have hg : Nat.gcd (2 * c) k = Nat.gcd h k := by rw [h2c, Nat.gcd_add_self_left]
  rw [hg] at f1
  generalize (∑ j ∈ Ico 1 k, 2 * c * j / k) = F1 at f1 ⊢
  generalize (∑ j ∈ Ico 1 k, c * j / k) = F2 at f2 ⊢
  generalize Nat.gcd h k = g1 at f1 ⊢
  generalize Nat.gcd c k = g2 at f2 ⊢
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at f1 f2
  have f1' : (2 : ℤ) * F1 + (n + 1) = 2 * c * n + g1 := by exact_mod_cast f1
  have f2' : (2 : ℤ) * F2 + (n + 1) = c * n + g2 := by exact_mod_cast f2
  push_cast
  linarith

/-! ### Pillai's function in range form, and splitting sums by parity -/

lemma pillai_eq (k : ℕ) : pillai k = ∑ i ∈ range k, Nat.gcd (i + 1) k := by
  unfold pillai
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ c ∈ range (2 * N), f c = ∑ i ∈ range N, (f (2 * i) + f (2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ f (2 * N + 1), Finset.sum_range_succ f (2 * N), ih,
      Finset.sum_range_succ (fun i => f (2 * i) + f (2 * i + 1)) N, add_assoc]

lemma sum_filter_even_odd_modulus (f : ℕ → ℤ) (m k : ℕ) (hk : k = 2 * m + 1) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Even (h + k)), f h = ∑ i ∈ range m, f (2 * i + 1) := by
  subst hk
  refine Finset.sum_nbij' (fun h => h / 2) (fun i => 2 * i + 1) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    simp only [mem_range]; omega
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter, mem_Ico, Nat.even_iff]; omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    show 2 * (h / 2) + 1 = h
    omega
  · intro i _
    show (2 * i + 1) / 2 = i
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    show f h = f (2 * (h / 2) + 1)
    congr 1; omega

lemma sum_filter_even_even_modulus (f : ℕ → ℤ) (n k : ℕ) (hk : k = 2 * (n + 1)) :
    ∑ h ∈ (Ico 1 k).filter (fun h => Even (h + k)), f h = ∑ i ∈ range n, f (2 * (i + 1)) := by
  subst hk
  refine Finset.sum_nbij' (fun h => h / 2 - 1) (fun i => 2 * (i + 1)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    simp only [mem_range]; omega
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_filter, mem_Ico, Nat.even_iff]; omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    show 2 * (h / 2 - 1 + 1) = h
    omega
  · intro i _
    show 2 * (i + 1) / 2 - 1 = i
    omega
  · intro h hh
    simp only [mem_filter, mem_Ico, Nat.even_iff] at hh
    show f h = f (2 * (h / 2 - 1 + 1))
    congr 1; omega

/-! ### Odd modulus -/

lemma pillai_odd_split (m k : ℕ) (hk : k = 2 * m + 1) :
    pillai k = k + 2 * ∑ i ∈ range m, Nat.gcd (2 * i + 1) k := by
  have h1 : pillai k = ∑ i ∈ range (2 * m), Nat.gcd (i + 1) k + k := by
    rw [pillai_eq, congrArg range hk, Finset.sum_range_succ]
    congr 1
    rw [← hk, Nat.gcd_self]
  have h2 : ∑ i ∈ range (2 * m), Nat.gcd (i + 1) k
      = ∑ i ∈ range m, (Nat.gcd (2 * i + 1) k + Nat.gcd (2 * i + 1 + 1) k) :=
    sum_range_two_mul (fun c => Nat.gcd (c + 1) k) m
  have h3 : ∑ i ∈ range m, Nat.gcd (2 * i + 1 + 1) k = ∑ i ∈ range m, Nat.gcd (2 * i + 1) k := by
    rw [← Finset.sum_range_reflect (fun i => Nat.gcd (2 * i + 1) k) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    show Nat.gcd (2 * i + 1 + 1) k = Nat.gcd (2 * (m - 1 - i) + 1) k
    have e : 2 * (m - 1 - i) + 1 = k - (2 * i + 1 + 1) := by omega
    rw [e, Nat.gcd_self_sub_left (by omega)]
  rw [h1, h2, Finset.sum_add_distrib, h3]
  ring

lemma pillai_odd_split_half (m k : ℕ) (hk : k = 2 * m + 1) :
    pillai k = k + 2 * ∑ i ∈ range m, Nat.gcd (i + m + 1) k := by
  have h1 : pillai k = ∑ i ∈ range (m + m), Nat.gcd (i + 1) k + k := by
    rw [pillai_eq, congrArg range (show k = m + m + 1 by omega), Finset.sum_range_succ]
    congr 1
    rw [show m + m + 1 = k by omega, Nat.gcd_self]
  have h2 : ∑ i ∈ range (m + m), Nat.gcd (i + 1) k
      = ∑ i ∈ range m, Nat.gcd (i + 1) k + ∑ i ∈ range m, Nat.gcd (m + i + 1) k :=
    Finset.sum_range_add (fun c => Nat.gcd (c + 1) k) m m
  have h3 : ∑ i ∈ range m, Nat.gcd (i + 1) k = ∑ i ∈ range m, Nat.gcd (i + m + 1) k := by
    rw [← Finset.sum_range_reflect (fun i => Nat.gcd (i + m + 1) k) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    show Nat.gcd (i + 1) k = Nat.gcd (m - 1 - i + m + 1) k
    have e : m - 1 - i + m + 1 = k - (i + 1) := by omega
    rw [e, Nat.gcd_self_sub_left (by omega)]
  have h4 : ∑ i ∈ range m, Nat.gcd (m + i + 1) k = ∑ i ∈ range m, Nat.gcd (i + m + 1) k :=
    Finset.sum_congr rfl fun i _ => by rw [add_comm m i]
  rw [h1, h2, h3, h4]; ring

/-- For odd `k`: `2 B(k) = 2k - 1 - P(k)`. -/
theorem two_mul_B_odd (m k : ℕ) (hk : k = 2 * m + 1) :
    2 * B k = 2 * (k : ℤ) - 1 - (pillai k : ℤ) := by
  have hkpos : 0 < k := by omega
  have hterm : ∀ i ∈ range m, S' (2 * i + 1) k
      = 1 + (Nat.gcd (2 * i + 1) k : ℤ) - 2 * (Nat.gcd (i + m + 1) k : ℤ) := by
    intro i _
    have he : Even (2 * i + 1 + k) := by rw [Nat.even_iff]; omega
    rw [S'_of_even _ _ hkpos he]
    have : (2 * i + 1 + k) / 2 = i + m + 1 := by omega
    rw [this]
  have hB : B k = (m : ℤ) + ((∑ i ∈ range m, Nat.gcd (2 * i + 1) k : ℕ) : ℤ)
      - 2 * ((∑ i ∈ range m, Nat.gcd (i + m + 1) k : ℕ) : ℤ) := by
    unfold B
    rw [sum_filter_even_odd_modulus _ m k hk, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
    simp
  have h1 := pillai_odd_split m k hk
  have h2 := pillai_odd_split_half m k hk
  rw [hB]
  generalize (∑ i ∈ range m, Nat.gcd (2 * i + 1) k) = X at h1 ⊢
  generalize (∑ i ∈ range m, Nat.gcd (i + m + 1) k) = Y at h2 ⊢
  generalize pillai k = P at h1 h2 ⊢
  subst hk
  push_cast
  omega

/-! ### Even modulus -/

lemma pillai_even_split (n k : ℕ) (hk : k = 2 * (n + 1)) :
    pillai k = 3 * (n + 1) + 2 * ∑ i ∈ range n, Nat.gcd (i + n + 2) k := by
  have h1 : pillai k = ∑ i ∈ range (n + 1), Nat.gcd (i + 1) k
      + ∑ i ∈ range (n + 1), Nat.gcd (n + 1 + i + 1) k := by
    rw [pillai_eq, congrArg range (show k = (n + 1) + (n + 1) by omega)]
    exact Finset.sum_range_add (fun c => Nat.gcd (c + 1) k) (n + 1) (n + 1)
  have h2 : ∑ i ∈ range (n + 1), Nat.gcd (i + 1) k
      = ∑ i ∈ range n, Nat.gcd (i + 1) k + (n + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    rw [hk]; exact Nat.gcd_mul_left_right 2 (n + 1)
  have h3 : ∑ i ∈ range (n + 1), Nat.gcd (n + 1 + i + 1) k
      = ∑ i ∈ range n, Nat.gcd (i + n + 2) k + k := by
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by congr 1; omega
    · rw [show n + 1 + n + 1 = k by omega, Nat.gcd_self]
  have h4 : ∑ i ∈ range n, Nat.gcd (i + 1) k = ∑ i ∈ range n, Nat.gcd (i + n + 2) k := by
    rw [← Finset.sum_range_reflect (fun i => Nat.gcd (i + n + 2) k) n]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    show Nat.gcd (i + 1) k = Nat.gcd (n - 1 - i + n + 2) k
    have e : n - 1 - i + n + 2 = k - (i + 1) := by omega
    rw [e, Nat.gcd_self_sub_left (by omega)]
  rw [h1, h2, h3, h4]
  omega

/-- For even `k = 2(n + 1)`: `B(k) = k - 1 + 2 P(k/2) - P(k)`. -/
theorem B_even (n k : ℕ) (hk : k = 2 * (n + 1)) :
    B k = (k : ℤ) - 1 + 2 * (pillai (n + 1) : ℤ) - (pillai k : ℤ) := by
  have hkpos : 0 < k := by omega
  have hterm : ∀ i ∈ range n, S' (2 * (i + 1)) k
      = 1 + 2 * (Nat.gcd (i + 1) (n + 1) : ℤ) - 2 * (Nat.gcd (i + n + 2) k : ℤ) := by
    intro i _
    have he : Even (2 * (i + 1) + k) := by rw [Nat.even_iff]; omega
    rw [S'_of_even _ _ hkpos he]
    have e1 : (2 * (i + 1) + k) / 2 = i + n + 2 := by omega
    have e2 : Nat.gcd (2 * (i + 1)) k = 2 * Nat.gcd (i + 1) (n + 1) := by
      rw [hk, Nat.gcd_mul_left]
    rw [e1, e2]; push_cast; ring
  have hU : pillai (n + 1) = ∑ i ∈ range n, Nat.gcd (i + 1) (n + 1) + (n + 1) := by
    rw [pillai_eq, Finset.sum_range_succ, Nat.gcd_self]
  have hB : B k = (n : ℤ) + 2 * ((∑ i ∈ range n, Nat.gcd (i + 1) (n + 1) : ℕ) : ℤ)
      - 2 * ((∑ i ∈ range n, Nat.gcd (i + n + 2) k : ℕ) : ℤ) := by
    unfold B
    rw [sum_filter_even_even_modulus _ n k hk, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
    simp
  have hP := pillai_even_split n k hk
  rw [hB]
  generalize (∑ i ∈ range n, Nat.gcd (i + 1) (n + 1)) = U at hU ⊢
  generalize (∑ i ∈ range n, Nat.gcd (i + n + 2) k) = Z at hP ⊢
  generalize pillai (n + 1) = P1 at hU ⊢
  generalize pillai k = P2 at hP ⊢
  subst hk
  push_cast
  omega

/-! ### Pillai's function at `2n`, and the closed form with the 2-adic valuation -/

lemma pillai_two_mul (n : ℕ) :
    pillai (2 * n) = 2 * pillai n + ∑ i ∈ range n, Nat.gcd (2 * i + 1) n := by
  have h1 : pillai (2 * n)
      = ∑ i ∈ range n, (Nat.gcd (2 * i + 1) (2 * n) + Nat.gcd (2 * i + 1 + 1) (2 * n)) := by
    rw [pillai_eq]
    exact sum_range_two_mul (fun c => Nat.gcd (c + 1) (2 * n)) n
  have h2 : ∀ i ∈ range n, Nat.gcd (2 * i + 1) (2 * n) + Nat.gcd (2 * i + 1 + 1) (2 * n)
      = Nat.gcd (2 * i + 1) n + 2 * Nat.gcd (i + 1) n := by
    intro i _
    have e1 : Nat.gcd (2 * i + 1) (2 * n) = Nat.gcd (2 * i + 1) n :=
      Nat.Coprime.gcd_mul_left_cancel_right n (Nat.coprime_two_left.mpr ⟨i, rfl⟩)
    have e2 : Nat.gcd (2 * i + 1 + 1) (2 * n) = 2 * Nat.gcd (i + 1) n := by
      rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, Nat.gcd_mul_left]
    rw [e1, e2]
  rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← pillai_eq]
  ring

/-- `P(2n) = 3 P(n)` for odd `n`. -/
lemma pillai_two_mul_odd (t n : ℕ) (hn : n = 2 * t + 1) : pillai (2 * n) = 3 * pillai n := by
  have h := pillai_two_mul n
  have hO : ∑ i ∈ range n, Nat.gcd (2 * i + 1) n = pillai n := by
    rw [congrArg range (show n = t + (t + 1) by omega), Finset.sum_range_add,
      Finset.sum_range_succ' (fun x => Nat.gcd (2 * (t + x) + 1) n) t]
    have e1 : ∑ i ∈ range t, Nat.gcd (2 * (t + (i + 1)) + 1) n
        = ∑ i ∈ range t, Nat.gcd (2 * i + 1 + 1) n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : 2 * (t + (i + 1)) + 1 = (2 * i + 1 + 1) + n := by omega
      rw [this, Nat.gcd_add_self_left]
    have e2 : Nat.gcd (2 * (t + 0) + 1) n = n := by
      rw [show 2 * (t + 0) + 1 = n by omega, Nat.gcd_self]
    rw [e1, e2]
    have h1 : pillai n = ∑ i ∈ range (2 * t), Nat.gcd (i + 1) n + n := by
      rw [pillai_eq, congrArg range hn, Finset.sum_range_succ, ← hn, Nat.gcd_self]
    rw [h1, sum_range_two_mul (fun c => Nat.gcd (c + 1) n) t, Finset.sum_add_distrib]
    ring
  rw [h, hO]; ring

/-- `P(2n) = 4 P(n) - 4 P(n/2)` for even `n`, written without subtraction. -/
lemma pillai_two_mul_even (t n : ℕ) (hn : n = 2 * t) :
    pillai (2 * n) + 4 * pillai t = 4 * pillai n := by
  have h := pillai_two_mul n
  have hO : ∑ i ∈ range n, Nat.gcd (2 * i + 1) n = 2 * ∑ i ∈ range t, Nat.gcd (2 * i + 1) n := by
    rw [congrArg range (show n = t + t by omega), Finset.sum_range_add]
    have e : ∑ i ∈ range t, Nat.gcd (2 * (t + i) + 1) n = ∑ i ∈ range t, Nat.gcd (2 * i + 1) n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : 2 * (t + i) + 1 = (2 * i + 1) + n := by omega
      rw [this, Nat.gcd_add_self_left]
    rw [e]; ring
  have hP : pillai n = ∑ i ∈ range t, Nat.gcd (2 * i + 1) n + 2 * pillai t := by
    have h1 : pillai n = ∑ i ∈ range t, (Nat.gcd (2 * i + 1) n + Nat.gcd (2 * i + 1 + 1) n) := by
      rw [pillai_eq, congrArg range hn]
      exact sum_range_two_mul (fun c => Nat.gcd (c + 1) n) t
    have h2 : ∑ i ∈ range t, Nat.gcd (2 * i + 1 + 1) n = 2 * pillai t := by
      rw [pillai_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hn, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, Nat.gcd_mul_left]
    rw [h1, Finset.sum_add_distrib, h2]
  generalize (∑ i ∈ range t, Nat.gcd (2 * i + 1) n) = W at hO hP
  omega

/-- `P(2^e m) = (e + 2) 2^(e-1) P(m)` for odd `m`, written without division. -/
lemma two_mul_pillai_two_pow_mul (m : ℕ) (hm : Odd m) (e : ℕ) :
    2 * pillai (2 ^ e * m) = (e + 2) * 2 ^ e * pillai m := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one =>
    obtain ⟨t, ht⟩ := hm
    rw [pow_one, pillai_two_mul_odd t m ht]; ring
  | more e ih0 ih1 =>
    have h := pillai_two_mul_even (2 ^ e * m) (2 ^ (e + 1) * m) (by ring)
    have e1 : 2 * (2 ^ (e + 1) * m) = 2 ^ (e + 2) * m := by ring
    rw [e1] at h
    have h' : (pillai (2 ^ (e + 2) * m) : ℤ) + 4 * (pillai (2 ^ e * m) : ℤ)
        = 4 * (pillai (2 ^ (e + 1) * m) : ℤ) := by exact_mod_cast h
    have ih0' : (2 : ℤ) * (pillai (2 ^ e * m) : ℤ) = ((e : ℤ) + 2) * 2 ^ e * (pillai m : ℤ) := by
      exact_mod_cast ih0
    have ih1' : (2 : ℤ) * (pillai (2 ^ (e + 1) * m) : ℤ)
        = ((e : ℤ) + 1 + 2) * 2 ^ (e + 1) * (pillai m : ℤ) := by exact_mod_cast ih1
    have goal' : (2 : ℤ) * (pillai (2 ^ (e + 2) * m) : ℤ)
        = ((e : ℤ) + 2 + 2) * 2 ^ (e + 2) * (pillai m : ℤ) := by
      linear_combination 2 * h' - 4 * ih0' + 4 * ih1'
    exact_mod_cast goal'

/-- The closed form of the even-parity part: with `e = v₂(k)`,
`(e + 2) B(k) = (e + 2)(k - 1) + [k odd] - P(k)`. -/
theorem B_closed_form (k : ℕ) (hk : 0 < k) :
    ((padicValNat 2 k : ℤ) + 2) * B k
      = ((padicValNat 2 k : ℤ) + 2) * ((k : ℤ) - 1) + (if Odd k then 1 else 0) - (pillai k : ℤ) := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hv : padicValNat 2 (2 ^ e * m) = e := by
    rw [padicValNat.mul (pow_ne_zero e two_ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rw [hv]
  rcases e with _ | e
  · obtain ⟨t, ht⟩ := hm
    have hB := two_mul_B_odd t m ht
    have hodd : Odd (2 ^ 0 * m) := by rw [pow_zero, one_mul]; exact ⟨t, ht⟩
    rw [if_pos hodd]
    simp only [pow_zero, one_mul]
    push_cast
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, 2 ^ e * m = n + 1 :=
      ⟨2 ^ e * m - 1, by
        have := Nat.pos_of_ne_zero (mul_ne_zero (pow_ne_zero e two_ne_zero) hm0); omega⟩
    have hk2 : 2 ^ (e + 1) * m = 2 * (n + 1) := by rw [← hn]; ring
    have hB := B_even n (2 ^ (e + 1) * m) hk2
    have hnotodd : ¬ Odd (2 ^ (e + 1) * m) := by
      rw [Nat.not_odd_iff_even]; exact ⟨2 ^ e * m, by ring⟩
    rw [if_neg hnotodd]
    have q0 := two_mul_pillai_two_pow_mul m hm e
    have q1 := two_mul_pillai_two_pow_mul m hm (e + 1)
    rw [hn] at q0
    have q0' : (2 : ℤ) * (pillai (n + 1) : ℤ) = ((e : ℤ) + 2) * 2 ^ e * (pillai m : ℤ) := by
      exact_mod_cast q0
    have q1' : (2 : ℤ) * (pillai (2 ^ (e + 1) * m) : ℤ)
        = ((e : ℤ) + 1 + 2) * 2 ^ (e + 1) * (pillai m : ℤ) := by exact_mod_cast q1
    have hP2 : (pillai (2 ^ (e + 1) * m) : ℤ) = ((e : ℤ) + 3) * 2 ^ e * (pillai m : ℤ) := by
      have hpow : (2 : ℤ) ^ (e + 1) = 2 * 2 ^ e := by ring
      rw [hpow] at q1'
      linarith
    rw [hB]
    push_cast
    linear_combination ((e : ℤ) + 3) * q0' - ((e : ℤ) + 2) * hP2

/-! ### Scaling: `S'(g r, g q) = S'(r, q)` when `g` and `r + q` are odd -/

lemma summand_shift (r q : ℕ) (hq : 0 < q) (hodd : ¬ Even (r + q)) (x : ℕ) :
    (-1 : ℤ) ^ (x + q + 1 + r * (x + q) / q) = - (-1 : ℤ) ^ (x + 1 + r * x / q) := by
  have e1 : r * (x + q) / q = r * x / q + r := by
    rw [Nat.mul_add, mul_comm r q, Nat.add_mul_div_left _ _ hq]
  have e2 : x + q + 1 + (r * x / q + r) = (x + 1 + r * x / q) + (r + q) := by ring
  rw [e1, e2, pow_add, (Nat.not_even_iff_odd.mp hodd).neg_one_pow]
  ring

lemma block_sum (r q : ℕ) (hq : 0 < q) (hodd : ¬ Even (r + q)) (c : ℕ) :
    ∑ i ∈ range (q + q), (-1 : ℤ) ^ (c + i + 1 + r * (c + i) / q) = 0 := by
  rw [Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := summand_shift r q hq hodd (c + i)
  rw [show c + (q + i) = c + i + q by ring, h]
  ring

lemma sum_range_odd_mul (r q : ℕ) (hq : 0 < q) (hodd : ¬ Even (r + q)) (s : ℕ) :
    ∑ j ∈ range ((2 * s + 1) * q), (-1 : ℤ) ^ (j + 1 + r * j / q)
      = ∑ j ∈ range q, (-1 : ℤ) ^ (j + 1 + r * j / q) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : (2 * (s + 1) + 1) * q = (2 * s + 1) * q + (q + q) := by ring
    rw [e, Finset.sum_range_add, ih, block_sum r q hq hodd, add_zero]

/-- Scaling: `S'(g r, g q) = S'(r, q)` when `g` and `r + q` are odd (no coprimality needed). -/
theorem S'_mul_of_odd (g r q : ℕ) (hq : 0 < q) (hg : Odd g) (hodd : ¬ Even (r + q)) :
    S' (g * r) (g * q) = S' r q := by
  obtain ⟨s, rfl⟩ := hg
  have hgpos : 0 < 2 * s + 1 := by omega
  rw [S'_eq, S'_eq]
  have hsum : ∀ j, (-1 : ℤ) ^ (j + 1 + (2 * s + 1) * r * j / ((2 * s + 1) * q))
      = (-1 : ℤ) ^ (j + 1 + r * j / q) := by
    intro j
    rw [mul_assoc, Nat.mul_div_mul_left _ _ hgpos]
  rw [Finset.sum_congr rfl fun j _ => hsum j]
  have h1 : 1 ≤ (2 * s + 1) * q := Nat.mul_pos hgpos hq
  rw [Finset.sum_Ico_eq_sub _ h1, Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hq),
    sum_range_odd_mul r q hq hodd s]

/-! ### The odd-parity part as a sum of primitive sums -/

/-- `S'(h, k) = 0` for coprime `h`, `k` with `h + k` even (Proposition 7.5 of the source). -/
theorem S'_coprime_even (h k : ℕ) (hk : 0 < k) (hc : Nat.Coprime h k) (he : Even (h + k)) :
    S' h k = 0 := by
  rw [S'_of_even h k hk he]
  have h1 : Nat.gcd h k = 1 := hc
  have h2 : Nat.gcd ((h + k) / 2) k = 1 := by
    have hdvd : (h + k) / 2 ∣ h + k := Nat.div_dvd_of_dvd (even_iff_two_dvd.mp he)
    have hc' : Nat.Coprime (h + k) k := by
      show Nat.gcd (h + k) k = 1
      rw [Nat.gcd_add_self_left]; exact hc
    exact Nat.Coprime.coprime_dvd_left hdvd hc'
  rw [h1, h2]; norm_num

/-- Only the reduced residues `h` with `h + k` odd contribute to the primitive sum. -/
lemma Sstar_eq (k : ℕ) (hk : 0 < k) :
    Sstar k = ∑ h ∈ (Ico 1 k).filter (fun h => Nat.Coprime h k ∧ ¬ Even (h + k)), S' h k := by
  unfold Sstar
  rw [← Finset.sum_filter_add_sum_filter_not ((Ico 1 k).filter fun h => Nat.Coprime h k)
    (fun h => ¬ Even (h + k)), Finset.filter_filter, Finset.filter_filter]
  have hz : ∑ h ∈ (Ico 1 k).filter (fun h => Nat.Coprime h k ∧ ¬¬ Even (h + k)), S' h k = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    simp only [mem_filter, not_not] at hh
    exact S'_coprime_even h k hk hh.2.1 hh.2.2
  rw [hz, add_zero]

/-- The odd-parity part is a sum of primitive sums over the odd divisors of `k`. -/
theorem A_eq_sum_odd_divisors (k : ℕ) (hk : 0 < k) :
    A k = ∑ g ∈ (Nat.divisors k).filter (fun g => Odd g), Sstar (k / g) := by
  unfold A
  have hmaps : ∀ h ∈ (Ico 1 k).filter (fun h => ¬ Even (h + k)),
      Nat.gcd h k ∈ (Nat.divisors k).filter (fun g => Odd g) := by
    intro h hh
    simp only [mem_filter, mem_Ico] at hh
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.gcd_dvd_right h k, hk.ne'⟩, ?_⟩
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    have h2 : 2 ∣ Nat.gcd h k := even_iff_two_dvd.mp hne
    have hh2 : 2 ∣ h := h2.trans (Nat.gcd_dvd_left h k)
    have hk2 : 2 ∣ k := h2.trans (Nat.gcd_dvd_right h k)
    exact hh.2 (even_iff_two_dvd.mpr (Dvd.dvd.add hh2 hk2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [mem_filter, Nat.mem_divisors] at hg
  obtain ⟨⟨⟨q, hq⟩, -⟩, hgodd⟩ := hg
  have hgpos : 0 < g := hgodd.pos
  subst hq
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  rw [Nat.mul_div_cancel_left _ hgpos, Sstar_eq q hqpos]
  refine Finset.sum_nbij' (fun h => h / g) (fun r => g * r) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨⟨⟨h1, h2⟩, hpar⟩, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    obtain ⟨r, rfl⟩ := hgh
    rw [Nat.gcd_mul_left] at hgcd
    have hcop : Nat.gcd r q = 1 := Nat.eq_of_mul_eq_mul_left hgpos (by rw [hgcd, mul_one])
    show g * r / g ∈ _
    rw [Nat.mul_div_cancel_left _ hgpos]
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨?_, (Nat.mul_lt_mul_left hgpos).mp h2⟩, hcop, ?_⟩
    · rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; simp at h1
      · exact h0
    · intro he
      apply hpar
      rw [← Nat.mul_add]
      exact he.mul_left g
  · intro r hr
    simp only [mem_filter, mem_Ico] at hr
    obtain ⟨⟨h1, h2⟩, hcop, hpar⟩ := hr
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨⟨Nat.mul_pos hgpos h1, (Nat.mul_lt_mul_left hgpos).mpr h2⟩, ?_⟩, ?_⟩
    · rw [← Nat.mul_add, Nat.even_mul, not_or]
      exact ⟨Nat.not_even_iff_odd.mpr hgodd, hpar⟩
    · rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨_, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    show g * (h / g) = h
    exact Nat.mul_div_cancel' hgh
  · intro r _
    show g * r / g = r
    exact Nat.mul_div_cancel_left r hgpos
  · intro h hh
    simp only [mem_filter, mem_Ico] at hh
    obtain ⟨⟨⟨h1, h2⟩, hpar⟩, hgcd⟩ := hh
    have hgh : g ∣ h := by
      have := Nat.gcd_dvd_left h (g * q)
      rwa [hgcd] at this
    obtain ⟨r, rfl⟩ := hgh
    show S' (g * r) (g * q) = S' (g * r / g) q
    rw [Nat.mul_div_cancel_left _ hgpos]
    apply S'_mul_of_odd g r q hqpos hgodd
    intro he
    apply hpar
    rw [← Nat.mul_add]
    exact he.mul_left g

/-! ### The split identity -/

/-- **The split identity.**  With `e = v₂(k)`,
`(e + 2) S(k) = (e + 2) (∑_{g ∣ k, g odd} S*(k/g) + k - 1) + [k odd] - P(k)`. -/
theorem split (k : ℕ) (hk : 0 < k) :
    ((padicValNat 2 k : ℤ) + 2) * S k
      = ((padicValNat 2 k : ℤ) + 2)
          * (∑ g ∈ (Nat.divisors k).filter (fun g => Odd g), Sstar (k / g) + ((k : ℤ) - 1))
        + (if Odd k then 1 else 0) - (pillai k : ℤ) := by
  rw [S_eq_A_add_B, A_eq_sum_odd_divisors k hk, mul_add, B_closed_form k hk]
  ring

/-! ### Convenient forms, and primes -/

/-- For odd `k`: `2 S(k) = 2 A(k) + 2k - 1 - P(k)`. -/
theorem two_mul_S_odd (m k : ℕ) (hk : k = 2 * m + 1) :
    2 * S k = 2 * A k + 2 * (k : ℤ) - 1 - (pillai k : ℤ) := by
  rw [S_eq_A_add_B, mul_add, two_mul_B_odd m k hk]
  ring

/-- For even `k = 2(n + 1)`: `S(k) = A(k) + k - 1 + 2 P(k/2) - P(k)`. -/
theorem S_even (n k : ℕ) (hk : k = 2 * (n + 1)) :
    S k = A k + (k : ℤ) - 1 + 2 * (pillai (n + 1) : ℤ) - (pillai k : ℤ) := by
  rw [S_eq_A_add_B, B_even n k hk]
  ring

lemma pillai_prime (p : ℕ) (hp : p.Prime) : pillai p + 1 = 2 * p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  rw [pillai_eq, Finset.sum_range_succ, Nat.gcd_self]
  have h1 : ∑ i ∈ range n, Nat.gcd (i + 1) (n + 1) = n := by
    have h2 : ∀ i ∈ range n, Nat.gcd (i + 1) (n + 1) = 1 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hc : Nat.Coprime (n + 1) (i + 1) :=
        (Nat.Prime.coprime_iff_not_dvd hp).mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))
      exact hc.symm
    rw [Finset.sum_congr rfl h2]
    simp
  rw [h1]; ring

/-- For an odd prime `p` the even-parity part vanishes. -/
theorem B_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) : B p = 0 := by
  obtain ⟨m, hm⟩ := hodd
  have h := two_mul_B_odd m p hm
  have hP : (pillai p : ℤ) + 1 = 2 * (p : ℤ) := by exact_mod_cast pillai_prime p hp
  linarith

/-- For an odd prime `p`, `A(p) = S(p)`. -/
theorem A_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) : A p = S p := by
  rw [S_eq_A_add_B, B_prime p hp hodd, add_zero]

end ThetaSum
