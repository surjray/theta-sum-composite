import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1
import OMADisproof.Chunks1
import OMADisproof.Chunks2
import OMADisproof.Chunks3
import OMADisproof.Chunks4

/-!
# The step `Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H2` is false

At `n = 375374`, `p = 2n+1 = 750749`, the step asks for `613^2 = 375769`, but the rows
`2k+1`, `613 ≤ k < 375374`, sum to `313068` (`long_rows`, assembled from the four chunk files).
-/

open Finset

namespace OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

theorem long_rows : ∑ k ∈ Ico 613 375374, G (2 * k + 1) 750749 = 313068 := by
  have h12 := sum_split (by norm_num) (by norm_num) part1 part2
  have h123 := sum_split (by norm_num) (by norm_num) h12 part3
  have h1234 := sum_split (by norm_num) (by norm_num) h123 part4
  rw [h1234]; norm_num

end OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

open OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2 in
/-- The step fails at `n = 375374`, `p = 2n+1 = 750749`. -/
theorem OMA.disproof : ¬ OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H2 := by
  intro hH
  have h := hH 375374 (by norm_num) (by norm_num)
  have hs : Nat.sqrt 375374 = 612 := by
    rw [show (375374 : ℕ) = 612 * 612 + 830 by norm_num]
    exact Nat.sqrt_add_eq 612 (by norm_num)
  rw [hs] at h
  have e : ∑ k ∈ Ico (612 + 1) 375374, ∑ j ∈ Ico 1 (2 * 375374 + 1),
      (-1 : ℤ) ^ ((2 * k + 1) * j / (2 * 375374 + 1)) =
      ∑ k ∈ Ico 613 375374, G (2 * k + 1) 750749 := rfl
  rw [e, long_rows] at h
  norm_num at h

#print axioms OMA.disproof
