# Audit of the steps for arXiv 2501.03234 on Left to Solve (18 and 19 December 2026)

Notes for people and agents who work on the reduction trees of
`Arxiv.2501.03234.conjecture_1_1` (S(p) > 0 for odd primes p) and of conjectures 4.1 to 4.3
(S(p) > p, 2p, 3p) on [Left to Solve](https://lefttosolve.com).

**In short.** One merged step is false; the pending reduction built on it has a false hypothesis;
every other step that could be evaluated holds at every prime below 10⁶, with the margins listed
below; and a sharper bound for a single row is proved in Lean. Nothing here proves a conjecture.

**What was read.** The 13 reduction files for this paper on the main branch of
`lefttosolve2/open-math-agents` at commit `d3d39de` (19 December 2026, 04:30 UTC); the four that
the Lean files here import are byte-identical to the copies they were checked against. The
pending pull requests whose titles name this paper were read from their heads on 19 December:
317994, 292645, 196865 and 270323 are evaluated in section 4; 267327 is not; 303068, 303044,
301008, 293150 and 293016 only split a step at one value of p or n; 190072 was not read.

**Notation.** For an odd prime p and odd a < p, the row is r(a) = Σ_{0<j<p} (−1)^⌊aj/p⌋, so that
S(p) = Σ_{a odd} r(a). Rows are indexed by k with a = 2k+1; n = (p−1)/2; tail(c) = Σ_{c≤k<n} r(2k+1).
G(x, y) = Σ_{0<j<y} (−1)^⌊xj/y⌋. M(p) = Σ_{a odd<p} p/a and D(p) = Σ_{a odd<p} ⌊p/a⌋.
F(p) = S(p)/p − ½ log p − c₀ with c₀ = 0.239934103632069 is the normalized fluctuation of the note
in `../note`. A step's margin is the quantity that it claims to be ≥ 0.

## 1. One merged step is false

**`Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H2`** states, for every prime p = 2n+1 ≥ 100000,

    ((Nat.sqrt n + 1 : ℕ) : ℤ)^2 ≤ ∑ k ∈ Ico (Nat.sqrt n + 1) n, ∑ j ∈ Ico 1 (2*n+1), (-1 : ℤ)^((2*k+1)*j/(2*n+1))

It fails at two primes, and at no other prime below 10⁶:

| p | n | p + 1 | ⌊√n⌋ | required (⌊√n⌋+1)² | sum of the rows | S(p) |
|---|---|---|---|---|---|---|
| 750,749 | 375,374 | 2·3·5³·7·11·13 | 612 | 375,769 | **313,068** | 3,456,788 |
| 810,809 | 405,404 | 2·3⁴·5·7·11·13 | 636 | 405,769 | **357,888** | 3,769,832 |

* **Lean.** `lean/OMADisproof/Main.lean` proves
  `theorem OMA.disproof : ¬ OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H2` at the first prime.
  It imports the site's modules `OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1` and
  `…_R2_H1_R1`, uses their merged lemmas `F_step`, `F_even`, `refl_gen` and `hardy_reciprocity`,
  proves a Euclid-type evaluator for the rows correct, and lets the kernel evaluate the 374,761
  rows (`decide +kernel`, in 188 chunks of at most 2,000 rows spread over four files; no
  `native_decide`). `lean/README.md` says how to check it (about 30 minutes on one core).
* **Ten seconds.** `python3 verify_false_step.py` evaluates both primes by the Euclid recursion,
  by floor sums, and from the definition on sampled rows.
* **Independent programs.** `steps_exact.c` (Euclid recursion), `leaf_check.c` (floor sums) and
  `rows_direct.c` (a count of the j with odd ⌊aj/p⌋, about p²/8 steps) share no code and agree.

So the reduction `conjecture_1_1.R1.H2.R1` cannot be completed. Its sibling H1 is proved and
correct. The parent step R1.H2 (M(p) ≤ 2S(p) for p ≥ 100000) is untouched: at p = 750,749 its
margin is 1.81p. The step's inequality also fails at 128 primes below 100,000 (largest 94,049),
outside its range.

The counterexample was found here on 18 December 2026 (21:55 UTC). Pull request 317994 on the site,
opened on 19 December (00:37 UTC) by another contributor, reports the same counterexample at
p = 750,749 and proposes a replacement reduction of R1.H2 (section 4). Pull request 292645 adds a
reduction of the false step itself, `conjecture_1_1.R1.H2.R1.H2.R1`: its H1 is a true harmonic
estimate, so its H2 is false (section 4).

## 2. Why: the step needs F(p) > 1.07 − ¼ log p

On the 68,906 primes from 100,000 to 10⁶ the step's margin is

    margin / p = F(p) + ¼ log p − 1.069      (largest deviation 0.018)

because the rows with k ≤ √n carry about p(¼ log p + 0.81) and the step budgets (⌊√n⌋+1)² ≈ p/2
for their rounding. The fluctuation F(p) is most negative when the odd parts of p + 1 or 2p − 1
are smooth: in the tangent expansion of the note, T(p) = 2 Σ cot(πν/2p) F_ν(p)/ν with
F_ν(m) = Σ_{j<ν/2} tan(πmj/ν), and F_ν(m) ≈ −(ν/π) log ν when m ≡ −1 or m ≡ 2⁻¹ (mod ν).
The lowest exact values: F(58,013) = −1.96 (2p − 1 = 3·5²·7·13·17), F(750,749) = −2.40,
F(810,809) = −2.39, F(869,399) = −2.15, F(2,972,969) = −2.28.

Beyond 10⁶ the evidence is a screen. `fscreen2.c` evaluates the expansion truncated at ν ≤ 1001
for every prime; against exact values on 100,000–200,000 its error is rms 0.036, largest 0.168. It
was run on all 50.8 million primes from 200,000 to 10⁹, keeping the 40 lowest values in each
doubling block. The 82 kept primes between 10⁶ and 4.2·10⁶ were then computed exactly: there the
step's margin is at least 0.37p. From 4.2·10⁶ to 10⁹ the screened F stays at least 0.70 above the
step's threshold (0.98 or more beyond 3.4·10⁷), far more than the screen's error. This is strong
evidence, not a proof, that 750,749 and 810,809 are the only failures below 10⁹; one failure is
enough to refute the step. The lowest screened F per doubling of p falls slowly, to −2.54 near
4.9·10⁸; the threshold falls by ¼ log 2 = 0.17 per doubling. The figure
`false_step_threshold.png` (drawn by `plot_false_step_threshold.py`) shows this.

## 3. The open steps on main: exact margins at every prime below 10⁶

"Smallest margin" is the minimum of margin/p over the primes below 10⁶ that the step is stated for.

| step | stated for | smallest margin (at p) | remark |
|---|---|---|---|
| `conjecture_1_1.R1.H2` : M(p) ≤ 2S(p) | p ≥ 10⁵ | 1.81p (750,749) | margin/p = 2F + ½ log p − 0.155 |
| `conjecture_1_1.R1.H2.R1.H2` | p ≥ 10⁵ | **−0.084p (750,749): false** | F + ¼ log p − 1.07 |
| `conjecture_1_1.R2.H1` : 5·B₁ + 2D ≥ 0 | every odd prime | 1.29p (17); for p ≥ 10⁵: 3.88p (180,179) | B₁ = Σ_{a odd, p/2<a<p} G(a, p mod a) |
| `conjecture_1_1.R2.H1.R1.H2` | p ≥ 128 | 1.51p (149) | the same quantity as R2.H1 in another form |
| `conjecture_1_1.R2.H2` : 5·B₂ + 2D ≥ 0 | every odd prime | 2.00p (3); for p ≥ 10⁵: 5.96p (115,133) | B₂ = Σ_{a odd, 3≤a<p/2} G(a, p mod a) |
| `conjecture_4_3.R2.H2` : 10·tail(96) + p ≥ 0 | p ≥ 10⁵ | 11.3p (107,099) | 10F + 5 log p − 29.2 |
| `conjecture_4_2.R1.H2.R2.H1`, `.H2` | p ≥ 10⁵ | 2.30p (107,099) | sum over inverse pairs, see section 6 |
| `conjecture_4_2.R1.H2.R3.H1`, `.H2` | p ≥ 10⁵ | premise never holds | 5·tail(224) + 7p ≥ 10.0p |
| `conjecture_4_1.R1.H2`, `conjecture_4_2.R1.H2`, `conjecture_4_2.R1.H2.R1.H1`, `conjecture_4_3.R1.H2` | p ≥ 10⁵ | premise never holds | premise: 2S(p) < M(p) |

The last two rows are steps of the form "premise → conclusion". They hold on this range only
because the premise fails; a proof still has to rule the premise out. (Their conclusions hold here
too: S(p) > 4.29p for every prime from 10⁵ to 10⁶. Below 10⁵ the premise 2S(p) < M(p) holds only
at p = 179.) The margins of R2.H1 and R2.H2 are not functions of F(p) alone, so the screen of
section 2 says nothing about them beyond 10⁶; at the 82 screened primes up to 4.2·10⁶ they are at
least 5.7p and 7.9p.

## 4. Pending reductions (pull requests on the site, read on 19 December)

| pull request | reduction | hypothesis | on the tested range |
|---|---|---|---|
| 317994 | `conjecture_1_1.R1.H2.R2` | H1: ⌊√(n/2)⌋² ≤ p·(Σ_{k<⌊√(n/2)⌋} 1/(2k+1) − ½ Σ_{k<n} 1/(2k+1)) for n ≥ 50000 | holds for 5·10⁴ ≤ n ≤ 2·10⁷; margin between 0.13515n and 0.13518n; margin/n → (γ + log 2 − 1)/2 = 0.13518 |
| | | H2: tail(⌊√(n/2)⌋) ≥ 0 for p ≥ 10⁵ | holds at all 68,906 primes below 10⁶; smallest value 0.590p at 750,749; margin/p = F + ¼ log p − 0.394 (largest deviation 0.014) |
| 292645 | `conjecture_1_1.R1.H2.R1.H2.R1` (of the false step) | H1: harmonic comparison | true (integral comparison); slack 305.5 at n = 375,374 |
| | | H2: sawtooth sum | **false**: short by 63,006.5 at n = 375,374 and by 48,198.5 at n = 405,404 |
| 292645 | `conjecture_1_1.R2.H1.R1.H2.R1` | H1: 29·(−B₁) ≤ p(4⌊log₂ p⌋ + 2) for primes p ≥ 128 | holds at every prime below 10⁶; smallest margin 4.86p (233); for p ≥ 10⁵: 17.4p |
| | | H2: p(10⌊log₂ p⌋ + 5) ≤ 29·D(p) for all p ≥ 128 | holds for 128 ≤ p ≤ 10⁷; smallest margin 7.70p at p = 128, growing |
| 196865 | `conjecture_1_1.R2.H2.R1` | H1: 5·(part of B₂ with ⌊p/a⌋ = 2) + D ≥ 0, every odd prime | holds below 10⁶; smallest 0.907p (43); for p ≥ 10⁵: 2.67p |
| | | H2: 5·(part of B₂ with ⌊p/a⌋ ≥ 3) + D ≥ 0, every odd prime | holds below 10⁶; smallest 0.510p (347); for p ≥ 10⁵: 1.08p (854,123) |
| 270323 | `conjecture_4_1.R1.H2.R1` | H1: if p ≥ 10⁵ and 2p+1 are prime, some odd a ≤ √(2p+1) has an odd inverse b with a < b < p | holds at all 6,575 such primes below 10⁶; the least a is at most 37 |
| | | H2: Σ r(a) ≥ 0 over odd a with odd inverse a′ > a and a² > 6p, for p ≥ 10⁵ | holds below 10⁶; smallest 0.80p (108,457); about p(0.127 log p − 0.45) |
| 267327 | `conjecture_1_1.R2.H1.R3` | real-valued double sums of cotangents | not evaluated |
| 303068, 303044, 301008, 293150, 293016 | splits of a step at one value (p = 3, p = 7, n = 3072, …) | the parent's statement on each side of the split | not evaluated separately; the parent's margins apply |

Remarks on 317994, the live replacement for the false step. Its H2 is the old step with the cut
moved from ⌊√n⌋ + 1 to ⌊√(n/2)⌋ and the right-hand side lowered to 0; it needs
F(p) > 0.39 − ¼ log p, which the data clear by 0.59 at the worst prime below 10⁶, by 1.04 at the
82 screened primes up to 4.2·10⁶, and by at least 1.38 in the screen from there to 10⁹ (whose
error is at most about 0.17). Its description says that the tail is at least 1.5n numerically;
that holds at every prime from 10⁵ to 10⁶ except the two primes of section 1, where the tail is
1.18n and 1.23n. For 292645's H2 the value was computed through the row identity of that file,
row(2k+1) = (p/(2k+1) − 1) + 2W_k/(2k+1), which was confirmed on 404 sampled rows at each of the
two primes.

## 5. A sharper bound for one row (proved in Lean)

**For a prime p and odd 3 ≤ a < p:  |r(a) − ⌊p/a⌋| ≤ (a − 1)/2.**
(`lean/OMADisproof/RowBound.lean`: `abs_G_le_half`, `row_near_quotient`; standard axioms.)

Proof. r(a) = ⌊p/a⌋ + G(a, m) with m = p mod a (Euclid step), and 0 < m < a is coprime to the odd
number a. If m ≤ (a+1)/2, the trivial bound |G(a, m)| ≤ m − 1 suffices. Otherwise put h = a − m;
then ⌊aj/m⌋ = j + ⌊hj/m⌋, so G(a, m) = H(h, m) with H(h, k) = Σ_{0<j<k} (−1)^(j+⌊hj/k⌋), and Hardy's
reciprocity H(h, m) = −1 − H(m, h) (h + m = a is odd) with the trivial bound |H(m, h)| ≤ h − 1 gives
|G(a, m)| ≤ h = a − m ≤ (a − 3)/2. The bound is attained: for every odd a ≤ 401 the minimum of
G(a, m) over m is −(a − 1)/2, at m = (a + 1)/2, that is, when a divides 2p − 1.

The reductions `conjecture_1_1.R1.H2.R1` and `R1.H2.R2` use r(a) ≥ p/a − a (`row_lower`), which
loses L² over the rows k < L. The bound above loses at most L(L+1)/2. For a reduction of R1.H2 of
that shape with the cut at L = λ√n, the harmonic comparison then holds, for large n, down to
λ = 0.41 (with the loss L², down to λ = 0.47; 317994 uses λ = 0.71), and "the long rows are
nonnegative" needs F(p) > c − ¼ log p with c = 0.57 + ½ log λ: 0.39 at λ = 0.71, 0.19 at λ = 0.47,
0.12 at λ = 0.41. The parent step itself needs c = 0.08, so none of these variants is easier than
the parent in kind; they only leave it more room. One such variant (cut ⌊√n⌋/2 + 1, long rows
≥ L(L+1)/2) is the column `alt_tail` of the tables: smallest margin 0.70p, at 750,749.

## 6. Notes for whoever continues

* **Where the difficulty is.** Every step above, and each conjecture, is a lower bound
  F(p) > c − κ log p with κ = ¼ or ½, for all primes beyond a fixed point. Fraser's theorem,
  S(p) = (p/2) log p + O(p (log p)^(19/20)), shows that each can fail at only finitely many primes,
  but its constant is not computed, and even with constant 1 the error term is below κ p log p only
  when (log p)^(1/20) > 1/κ: for κ = ¼ that is p > exp(4²⁰). No finite computation meets such a
  threshold. A proof needs a different estimate of the fluctuation, with explicit constants, of
  the size the data show: F(p) > −2.6 at every prime below 10⁹ (exact below 10⁶, screened above),
  while the note proves that F(k) is of order (log log k)² in both directions infinitely often
  over all moduli k.
* **How much room each statement leaves.** Lowest F seen: −2.40 exactly (750,749), −2.54 screened
  (near 4.9·10⁸). Thresholds at p = 10⁶: Conjecture 1.1 −7.15; parent R1.H2 −3.38; 317994's H2
  −3.06; the false step −2.38. All fall by 0.17 per doubling of p (Conjecture 1.1 by 0.35).
* **Row evaluation in Lean.** The evaluator `ev` of `lean/OMADisproof/Core.lean` certifies any
  finite set of rows by `decide +kernel`. Cost here: about 2.8 ms per row, and about 50 MB per
  2,000-row declaration that is not released until the file ends; keep declarations to a few
  thousand rows and files to about 100,000 rows.
* **A faster disproof may be possible.** The site's finite check below 100,000
  (`conjecture_1_1.R1.H1.R1`) obtains S(p) from one product of packed integers. With it,
  S(750749) = 3456788 could come from a few multiplications of 30-megabit integers, and the false
  step's sum is S(p) minus the 613 short rows, which the row evaluator gives in two seconds. This
  was not attempted; it matters once the site's checker accepts step disproofs as single files.
* **Identities behind the existing reductions.** r(a) = ⌊p/a⌋ + G(a, p mod a) (Euclid step).
  For odd a, r(a) = Σ_x σ(x)σ(ax) with σ(x) = (−1)^x on the residues 0 < x < p; hence r(a) = r(a′)
  when the inverse a′ of a is odd, and r(a) = −r(p − a′) when a′ is even. So the rows with even
  inverse cancel in pairs and S(p) = p − 1 + 2 Σ r(a) over odd a with odd inverse a′ > a > 1
  (the form used in `conjecture_4_2.R1.H2.R2` and in 270323).
* **Primes worth testing a new step on.** F is lowest where the odd parts of p + 1 and 2p − 1 are
  smooth. `data/screen_lowest_F_per_block.csv` lists the 40 lowest screened primes in each
  doubling block up to 10⁹; `./steps_exact p p` evaluates every column at one prime in seconds,
  up to about 10⁸.

## 7. Files

| file | what it is |
|---|---|
| `lean/OMADisproof/*.lean`, `lean/README.md` | the Lean disproof of the false step, the row bound of section 5, and how to check them |
| `verify_false_step.py` | the ten-second check of section 1 (standard library) |
| `steps_exact.c` | exact values of every step quantity at all primes in a range (Euclid recursion) |
| `leaf_check.c` | the same for the steps on main, by floor sums |
| `rows_direct.c` | the false step's sum at single primes, by direct count |
| `fscreen2.c` | the screen of F(p) by the truncated tangent expansion |
| `reference_small.py` | every column of `steps_exact` recomputed from the wording of the Lean statements, for the primes up to 887 |
| `summarize_steps.py` | the summary and the fits quoted above; its output is `data/summary_below_1e6.txt` |
| `plot_false_step_threshold.py`, `false_step_threshold.png` | the figure |
| `data/steps_exact_3_999983.csv.gz` | the table for all 78,497 odd primes below 10⁶ |
| `data/steps_exact_screened_1e6_4.2e6.csv` | the same columns at the 82 lowest screened primes between 10⁶ and 4.2·10⁶ |
| `data/screen_lowest_F_per_block.csv` | the 40 lowest screened F per doubling block, 2·10⁵ to 10⁹ |

Columns of the tables: `p`, `S`, `F` (in the merged table), then
`m_11_R1_H2` = 2S − M (rounded to 0.001);
`m_11_R1_H2_R1_H2` = tail(⌊√n⌋+1) − (⌊√n⌋+1)²;
`m_11_R2_H1` = 5B₁ + 2D; `m_11_R2_H2` = 5B₂ + 2D;
`m_43_R2_H2` = 10·tail(96) + p;
`m_42_R1_H2_R2` = 6R − (p+5) if p ≡ 1 (mod 3) and 2R − (p+1) if p ≡ 2 (mod 3), with R the sum of
r(a) over odd a > 3 with odd inverse a′ > a (the step asks for > 0);
`v_42_R1_H2_R3_premise` = 5·tail(224) + 7p (the premise holds where this is negative);
`pr317994_H2` = tail(⌊√(n/2)⌋);
`pr292645_R2H1R1H2R1_H1` = p(4⌊log₂ p⌋ + 2) + 29B₁;
`pr196865_H1`, `pr196865_H2` = 5·(the part of B₂ with ⌊p/a⌋ = 2, resp. ≥ 3) + D;
`pr270323_H2` = the sum of r(a) over odd a with odd inverse a′ > a and a² > 6p;
`pr270323_H1_a` = the least odd a with a² ≤ 2p+1 and an odd inverse b, a < b < p, when 2p+1 is
prime (−1 when 2p+1 is composite);
`alt_tail` = tail(L) − L(L+1)/2 with L = ⌊√n⌋/2 + 1 (integer division).
Below 100,000 most steps do not apply; the values are there to show where the cutoffs matter.

Reproduce:

    gcc -O3 -march=native -fopenmp -o steps_exact steps_exact.c -lm
    ./steps_exact 3 999999 > table.csv                 # about 17 minutes on two cores
    python3 reference_small.py table.csv 900           # literal definitions, primes up to 887
    python3 summarize_steps.py table.csv               # the numbers of sections 2 to 4
    gcc -O3 -march=native -fopenmp -o leaf_check leaf_check.c -lm && ./leaf_check range 100000 200000
    gcc -O3 -march=native -fopenmp -o rows_direct rows_direct.c && ./rows_direct 750749 810809
    gcc -O3 -march=native -fopenmp -o fscreen2 fscreen2.c -lm && ./fscreen2 screen 200000 1000000000 1001 40

The mathematics, the Lean proofs, the programs and these notes were produced in sessions with Claude.
