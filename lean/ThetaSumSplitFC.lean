import ThetaSumSplit
import ThetaSumBound
import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS

/-!
# Bridge to formal-conjectures

`ThetaSumSplit.lean` restates the definitions of `S'` and `S` so that it needs Mathlib only.
This file checks that they are the definitions of google-deepmind/formal-conjectures
(`FormalConjectures/Arxiv/2501.03234/ArithmeticSumS.lean`, commit 9097e2f9): the two pairs agree
by `rfl`, so the results of `ThetaSumSplit.lean` and `ThetaSumBound.lean` hold for
`Arxiv.«2501.03234».S`.

To compile: inside a formal-conjectures checkout, place `ThetaSumSplit.lean` and
`ThetaSumBound.lean` at the root, declare `[[lean_lib]] name = "ThetaSumSplit"` and
`[[lean_lib]] name = "ThetaSumBound"` in `lakefile.toml`, run
`lake build ThetaSumSplit ThetaSumBound FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS`, then
`lake env lean ThetaSumSplitFC.lean`.
-/

namespace ThetaSum

theorem S'_eq_formalConjectures : S' = Arxiv.«2501.03234».S' := rfl

theorem S_eq_formalConjectures : S = Arxiv.«2501.03234».S := rfl

/-- The split identity, stated for the formal-conjectures sum `Arxiv.«2501.03234».S`. -/
theorem split_formalConjectures (k : ℕ) (hk : 0 < k) :
    ((padicValNat 2 k : ℤ) + 2) * Arxiv.«2501.03234».S k
      = ((padicValNat 2 k : ℤ) + 2)
          * (∑ g ∈ (Nat.divisors k).filter (fun g => Odd g), Sstar (k / g) + ((k : ℤ) - 1))
        + (if Odd k then 1 else 0) - (pillai k : ℤ) := by
  rw [← S_eq_formalConjectures]
  exact split k hk

/-- For an odd prime `p`, the formal-conjectures sum `S p` is the odd-parity part `A p`. -/
theorem S_formalConjectures_prime (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Arxiv.«2501.03234».S p = A p := by
  rw [← S_eq_formalConjectures]
  exact (A_prime p hp hodd).symm

/-- The formal-conjectures sum is negative at `3·5·7·11·13·17·19·23·29`. -/
theorem S_formalConjectures_neg : Arxiv.«2501.03234».S 3234846615 < 0 := by
  rw [← S_eq_formalConjectures]
  exact S_neg_3234846615

/-- For the formal-conjectures sum, `S(k)/k` is unbounded below. -/
theorem S_formalConjectures_unbounded_below (N : ℕ) :
    ∃ k : ℕ, 0 < k ∧ Arxiv.«2501.03234».S k < -(N : ℤ) * (k : ℤ) := by
  rw [← S_eq_formalConjectures]
  exact S_div_unbounded_below N

end ThetaSum
