import OMADisproof.Core

/-!
# A sharp bound for one row

For odd `a` and `0 < m < a` coprime to `a`,
`|G a m| ≤ (a - 1) / 2`, where `G a m = ∑_{0<j<m} (-1)^⌊a j / m⌋` (`abs_G_le_half`).
For `m ≤ (a+1)/2` this is the trivial bound `m - 1`. For larger `m`, `G a m = H (a - m) m`, and
Hardy's reciprocity `H h k = -1 - H k h` with the trivial bound for `H m (a - m)` gives `a - m`.

Consequently every odd row `3 ≤ a < p` at a prime `p` is within `(a - 1) / 2` of `⌊p / a⌋`
(`row_near_quotient`). The reductions `conjecture_1_1.R1.H2.R1` and `conjecture_1_1.R1.H2.R2`
use the weaker per-row loss `a`.
-/

open Finset

namespace OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2 (F_step)

lemma abs_G_le (a b : ℕ) : |G a b| ≤ ((b - 1 : ℕ) : ℤ) := by
  unfold G
  calc |∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b)|
      ≤ ∑ j ∈ Ico 1 b, |(-1 : ℤ) ^ (a * j / b)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j ∈ Ico 1 b, (1 : ℤ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [abs_pow, abs_neg, abs_one, one_pow]
    _ = ((b - 1 : ℕ) : ℤ) := by simp

lemma abs_H_le (h k : ℕ) : |H h k| ≤ ((k - 1 : ℕ) : ℤ) := by
  unfold H
  calc |∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + h * j / k)|
      ≤ ∑ j ∈ Ico 1 k, |(-1 : ℤ) ^ (j + h * j / k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j ∈ Ico 1 k, (1 : ℤ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [abs_pow, abs_neg, abs_one, one_pow]
    _ = ((k - 1 : ℕ) : ℤ) := by simp

/-- For odd `a` and `0 < m < a` coprime to `a`: `|G a m| ≤ (a - 1) / 2`. -/
theorem abs_G_le_half {a m : ℕ} (ha : Odd a) (hm : 0 < m) (hma : m < a)
    (hcop : Nat.Coprime a m) : |G a m| ≤ (((a - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨t, rfl⟩ := ha
  by_cases h : m ≤ t + 1
  · have h1 := abs_G_le (2 * t + 1) m
    have h2 : ((m - 1 : ℕ) : ℤ) ≤ (((2 * t + 1 - 1) / 2 : ℕ) : ℤ) := by
      have : m - 1 ≤ (2 * t + 1 - 1) / 2 := by omega
      exact_mod_cast this
    linarith
  · have hsh : G (2 * t + 1) m = H (2 * t + 1 - m) m := G_shift hm (by omega)
    have hc : Nat.Coprime (2 * t + 1 - m) m :=
      (Nat.coprime_sub_self_left (by omega)).mpr hcop
    have hodd : Odd ((2 * t + 1 - m) + m) := by
      rw [Nat.sub_add_cancel (by omega)]; exact ⟨t, rfl⟩
    have hrec := H_recip (h := 2 * t + 1 - m) (k := m) (by omega) hm hc hodd
    have hb := abs_le.mp (abs_H_le m (2 * t + 1 - m))
    have h3 : ((2 * t + 1 - m - 1 : ℕ) : ℤ) + 1 ≤ (((2 * t + 1 - 1) / 2 : ℕ) : ℤ) := by
      have : 2 * t + 1 - m - 1 + 1 ≤ (2 * t + 1 - 1) / 2 := by omega
      exact_mod_cast this
    rw [hsh, hrec, abs_le]
    constructor <;> linarith [hb.1, hb.2]

/-- Every odd row `3 ≤ a < p` at a prime `p` is within `(a - 1) / 2` of `⌊p / a⌋`. -/
theorem row_near_quotient {p a : ℕ} (hp : p.Prime) (ha : Odd a) (ha3 : 3 ≤ a) (hap : a < p) :
    |(∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)) - ((p / a : ℕ) : ℤ)| ≤ (((a - 1) / 2 : ℕ) : ℤ) := by
  have hcop : Nat.Coprime a p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hrem : 1 ≤ p % a := by
    by_contra hz
    have hz' : p % a = 0 := by omega
    have hd : a ∣ p := Nat.dvd_of_mod_eq_zero hz'
    have hg : Nat.gcd a p = a := Nat.gcd_eq_left hd
    rw [Nat.Coprime.gcd_eq_one hcop] at hg
    omega
  have hm := abs_G_le_half ha (by omega : 0 < p % a) (Nat.mod_lt p (by omega))
    (cop_mod_left hcop)
  unfold G at hm
  rw [F_step a p (by omega) hrem, if_pos ha, add_sub_cancel_left]
  exact hm

end OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

#print axioms OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2.row_near_quotient
