# The theta-function sum S(k) at composite k

Theorems, a Lean 4 formalization and exact computations for the sum

    S(k) = sum_{h=1}^{k-1} S(h,k),    S(h,k) = sum_{j=1}^{k-1} (-1)^(j + 1 + floor(h j / k)),

of Hardy sums, studied by Berndt, Bhat, Meyer, Xie and Zaharescu
([arXiv:2501.03234](https://arxiv.org/abs/2501.03234); Results in Mathematics 81 (2026),
[doi:10.1007/s00025-025-02584-2](https://doi.org/10.1007/s00025-025-02584-2)).
Their conjectures are about prime k. This repository is about every k.

## Results

Notation: A(k) is the part of S(k) with h + k odd, P(k) = sum_{i=1}^{k} gcd(i,k) is Pillai's
function, v2(k) is the exponent of 2 in k.

| # | Statement | Status |
|---|---|---|
| 1 | S(k) = A(k) + k - 1 + [k odd]/2 - P(k)/(v2(k)+2) for every k >= 1 | proved, formalized in Lean. For odd k it is already Lemma 1 of Yu ([doi:10.5281/zenodo.24712485](https://doi.org/10.5281/zenodo.24712485)); the case of even k was not found elsewhere |
| 2 | S(h,k) = 1 + gcd(h,k) - 2 gcd((h+k)/2, k) when h + k is even | proved, formalized. Restates two cases of Theorem 7.8 of Berndt et al. in one formula |
| 3 | \|A(k)\| <= (2/pi^2) k (log k + 2)^2 for every k >= 1 | proved, formalized. Extends the bound of Fraser for primes ([doi:10.5281/zenodo.23935368](https://doi.org/10.5281/zenodo.23935368)) to every modulus |
| 4 | S(k) < 0 whenever P(k) >= (v2(k)+2)(k + (2/pi^2) k (log k + 2)^2); S(3234846615) < 0; for every N there is k with S(k) < -N k | proved, formalized |
| 5 | S(k) < 0 for the product of the first r odd primes, for every r >= 9; min_{k <= x} S(k)/k = -exp((log 2 + o(1)) log x / log log x) | proved in the note, not formalized |
| 6 | Half-range form. For odd k >= 3: A(k) = k - 1 + E(k) + 2 rest(k), where rest(k) = sum_{h=2}^{(k-1)/2} sum_{j odd, j < k} (-1)^floor(hj/k) and E(k) is the sum of phi(d) over the divisors d > 1 of k with k/d = 3 mod 4, so 0 <= E(k) <= (k-1)/2. For even k >= 4: A(k) = k + [k = 2 mod 4] + 2 rest_e(k), with the same inner sum over odd h, 3 <= h < k/2 | proved in the note (Section 6), checked from the definitions for all k <= 2001, not formalized. For odd primes it is the identity S(k) = k - 1 + 2 rest(k) of [issue 7589 of google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/issues/7589) (24 October 2026); the terms for composite k and the case of even k were not found elsewhere |
| 7 | A(k) > 0 for every k >= 2 | **open** (conjecture). True for 2 <= k <= 100000 by exact computation; for primes it is Conjecture 1.1 of Berndt et al. For odd k <= 100000 it already follows, through item 6, from the computation reported in issue 7589 (rest(k) >= 0 for all odd k <= 100000). Item 12 proves it for almost all k |
| 8 | A(k) = (k/2) log k + O(k (log k)^(1-eta)) for some eta > 0 | **open** (conjecture). For primes it is Fraser's theorem. By item 9 it is equivalent to T(k) = O(k (log k)^(1-eta)); item 10 proves it on average over k, and item 12 for almost all k |
| 9 | Decomposition at every modulus. For every k >= 2: A(k) = Psi(k) + T(k), where T(k) = 2 sum_{nu odd, 3 <= nu < k} cot(pi nu / 2k) F_nu(k)/nu, F_nu(n) = sum_{t=1}^{(nu-1)/2} tan(pi n t/nu), and the smooth term satisfies \|Psi(k) - (k/2) log k - c0 k\| <= 3/2 with c0 = 0.23993... | proved in the note (Section 7), checked numerically, not formalized. For primes it is the decomposition of Fraser. The reciprocity law behind it is proved here at every modulus, without coprimality; for even moduli it needs a second integral kernel, which was not found elsewhere |
| 10 | Mean values. sum_{k <= x} A(k) = (1/4) x^2 log x + (c0/2 - 1/8) x^2 + O(x^(3/2+eps)) and sum_{k <= x} S(k) = (1/4 - 1/pi^2) x^2 log x + c1 x^2 + O(x^(3/2+eps)) with c1 = 0.3240...; so S(k) is positive on average | proved in the note (Section 8) with the bound of Weil and Estermann for Kloosterman sums; checked numerically for x <= 100000; not formalized. Not found elsewhere. The mean value of P(k) over odd k that enters is Theorem 5.1 of Berndt et al. |
| 11 | The fluctuation A(k)/k - (1/2) log k - c0 equals, up to O(1/k), a sum over odd q of functions of k with period q, with weights close to (pi/2)/q^2 | the identity is proved (Section 9). Its truncation was compared with exact values: correlation 0.9988 for 2500 < k <= 100000 with q <= 1001, and agreement within 0.022 at fourteen moduli up to 3.3e9. The suggested size O((log log k)^2) of the fluctuation is a question, not a result |
| 12 | Mean square and almost all moduli. sum_{k <= x} (A(k) - (k/2) log k - c0 k)^2 = O(x^3). Hence, for every function psi that tends to infinity, \|A(k) - (k/2) log k\| <= k psi(k) for almost all k; A(k) <= 0 for at most O(x/(log x)^2) values of k <= x; and S(k) <= 0 for at most O(x/(log x)^0.086) values of k <= x, so S(k) > 0 and S(k) ~ (k/2) log k for almost all k | proved in the note (Section 10) with the bound of Weil and Estermann for Kloosterman sums, used there at even moduli as well; each identity and bound of the proof was tested numerically; not formalized. Not found elsewhere. On the table of A(k) the sum is 0.088 x^3 at x = 100000. The share of k <= x with S(k) <= 0 is 0.10%, 1.51% and 2.55% at x = 10^3, 10^4 and 10^5 and still grows there: the bound decays too slowly to show in this range |

Item 4 answers a remark of Berndt et al., who found 151 negative values of S(k) for k <= 10^4 and
wrote that S(k)/k is perhaps unbounded on the negative side. The first arXiv version of their paper
conjectured that S(k) < 0 only at multiples of 3 or 5; the third version records the counterexamples
S(17017) = -2364 and S(19019) = -20578. Item 1 explains them: the sign of S(k) is decided by the
size of P(k)/k. Up to 100000 there are 2553 negative values, 71 of them at k prime to 15.

## Files

| Path | Content |
|---|---|
| `note/theta_sum_composite.tex`, `.pdf` | the note, fifth version: statements, proofs, tables, references (31 pages) |
| `note/fluctuation_model_vs_exact.png` | Figure 1 of the note |
| `lean/ThetaSumSplit.lean` | items 1 and 2 (741 lines) |
| `lean/ThetaSumBound.lean` | items 3 and 4 (1048 lines) |
| `lean/ThetaSumSplitFC.lean` | the same statements for the definitions of google-deepmind/formal-conjectures (`Arxiv.«2501.03234».S`) |
| `computations/theta_A_all_k.c` | exact A(k) for 2 <= k <= K (Euclidean floor sums; checked against the definition for k <= 400) |
| `computations/A_values_2_100000.csv` | the values A(k), 2 <= k <= 100000 |
| `computations/half_range_check.c` | item 6 from the definitions: every pair (h,k) with k <= KFULL, and the half-range sums for k <= KHALF |
| `computations/half_range_sums_3_5000.csv` | rest(k) and rest_e(k) from the definition, 3 <= k <= 5000 |
| `computations/evidence_tables.py` | every number that the note quotes for k <= 100000, from the table of A(k) (NumPy only) |
| `computations/theta_A_single_k.c` | exact A(k) for single moduli k < 2^32 |
| `computations/A_values_selected_large_k.txt` | A(k) at six moduli between 3.3e8 and 3.3e9 (Table 5 of the note) |
| `computations/decomposition_checks.py` | the numerical checks of items 9 to 12 and the numbers quoted in Sections 7 to 10 of the note (NumPy only) |
| `computations/decomposition_checks_output.txt` | the output of that script |
| `literature/S_k_composite_literature_check.md` | working notes: prior work on S(k) at composite k |
| `literature/A_k_positivity_open_status_check.md` | working notes: whether item 7 is open and whether it was stated before |

## Checking the Lean files

Lean 4.33.1 with Mathlib v4.33.1 (the revision pinned by formal-conjectures at commit `9097e2f9`).
No `sorry`; `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for every main theorem.

1. `ThetaSumSplit.lean` imports Mathlib only: `lake env lean ThetaSumSplit.lean` in any project with that Mathlib.
2. `ThetaSumBound.lean` imports `ThetaSumSplit`: add both files as libraries
   (`[[lean_lib]] name = "ThetaSumSplit"` and `[[lean_lib]] name = "ThetaSumBound"` in `lakefile.toml`),
   then `lake build ThetaSumSplit ThetaSumBound`.
3. `ThetaSumSplitFC.lean`: in a formal-conjectures checkout with the two libraries added,
   `lake build ThetaSumSplit ThetaSumBound FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS`, then
   `lake env lean ThetaSumSplitFC.lean`.

Main theorems (namespace `ThetaSum`): `split`, `S'_of_even`, `B_closed_form`, `A_eq_sum_odd_divisors`,
`k_mul_S'` (finite Fourier formula at every modulus), `abs_A_le`, `abs_A_le_log`, `abs_S_prime_le`,
`S_neg_of_pillai_ge`, `S_neg_3234846615`, `S_div_unbounded_below`.

## Reproducing the computations

    gcc -O3 -march=native -fopenmp -o theta_A_all_k computations/theta_A_all_k.c
    ./theta_A_all_k 100000 400 A_rerun.csv
    cmp A_rerun.csv computations/A_values_2_100000.csv

About 3 minutes on two cores. The program first compares its formula for S(h,k) with the definition for
all pairs with k <= 400, then prints the number of k with A(k) <= 0 (it is 0) and the last k with
A(k) <= c k for c = 1, ..., 6 (8, 314, 5774, 75074 for c = 1, ..., 4).

    gcc -O3 -march=native -fopenmp -o half_range_check computations/half_range_check.c
    ./half_range_check 2001 5000 half_rerun.csv
    cmp half_rerun.csv computations/half_range_sums_3_5000.csv
    python3 computations/evidence_tables.py computations/A_values_2_100000.csv computations/half_range_sums_3_5000.csv

About 15 seconds and 1 second. The first program checks item 6 on all 2,001,000 pairs (h,k) with
k <= 2001 and prints the zeros of the half-range sums up to 5000 (k = 3, 4, 5, 6, 8, 9, 14). The
script prints the counts, thresholds and tables of the note. Cross-checks: with item 1 the table
reproduces S(945) = -296, S(3465) = -7800, S(10395) = -40726, S(17017) = -2364 and S(19019) = -20578
from Berndt et al., and their count of 151 negative values for k <= 10^4; with item 6 it gives
rest(k) >= 0 for all odd k <= 100000, with zeros at 3, 5, 9, as reported in issue 7589, and
rest_e(k) >= 0 for all even k <= 100000, with zeros at 4, 6, 8, 14.

    python3 computations/decomposition_checks.py computations/A_values_2_100000.csv --large
    gcc -O3 -march=native -fopenmp -o theta_A_single_k computations/theta_A_single_k.c
    ./theta_A_single_k 334639304 669278609 669278611 1673196524 3346393049 3346393051

About 35 seconds for the script; its output should agree with
`computations/decomposition_checks_output.txt` up to the last digits. It checks the reciprocity law
on 2006 pairs of moduli, the decomposition of item 9 for every k <= 300, the identities and bounds
in the proofs of items 10 and 12 (among them the bound for Kloosterman sums, for all moduli up to
256), both mean values and the mean square on the table of A(k), and the periodic model of item 11. The
program takes about eleven minutes on two cores for the six moduli and reproduces
`computations/A_values_selected_large_k.txt`.

## How this was produced, and what has not been checked

The mathematics, the Lean proofs, the programs and the texts were produced in sessions with Claude.
Items 1 to 4 are machine-checked. Items 5, 6, 9, 10 and 12 and the identity of item 11 were
checked numerically. The literature search covered the web, arXiv, Crossref, Zenodo, GitHub and the
SciSpace index on 11 and 12 December 2026; for items 9 to 11 the web and the SciSpace index were
searched again on 12 December 2026, and for item 12 on 13 December 2026.

## Licence

Lean files and programs: Apache License 2.0 (text in `LICENSE`). Note, tables and the other texts:
Creative Commons Attribution 4.0 International, https://creativecommons.org/licenses/by/4.0/.
