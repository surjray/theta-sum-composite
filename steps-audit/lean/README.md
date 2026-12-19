# Lean: the step `Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H2` is false, and a sharp bound for one row

`OMADisproof/Main.lean` proves

```lean
theorem OMA.disproof : ¬ OMA.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1.H2
```

at n = 375374 (p = 750749), against the step exactly as merged on Left to Solve.

| file | content |
|---|---|
| `OMADisproof/Core.lean` | the sums G and H, the identities that drive the Euclid recursion, the evaluator `ev` and its correctness theorem `ev_sound`, the row sums `rowsum` and `treesum` with their correctness theorems, and a small check at p = 101 |
| `OMADisproof/Chunks1.lean` … `Chunks4.lean` | the 374761 rows 613 ≤ k < 375374 at p = 750749 in 188 chunks of at most 2000 rows, each evaluated by the kernel (`decide +kernel`), and their partial sums |
| `OMADisproof/Main.lean` | the total 313068 and the disproof |
| `OMADisproof/RowBound.lean` | independent of the disproof: `abs_G_le_half` (for odd a and 0 < m < a coprime to a, \|G a m\| ≤ (a − 1)/2) and `row_near_quotient` (at a prime p, every odd row 3 ≤ a < p is within (a − 1)/2 of ⌊p/a⌋) |

What the proof uses from the site: the lemmas `F_step`, `F_even` and `refl_gen` of
`OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2` and `hardy_reciprocity` of
`OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1`, and the statement `H2` of
`OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1`. No `native_decide`, no `sorry`;
`#print axioms OMA.disproof` reports `propext`, `Classical.choice` and `Quot.sound`.

`RowBound.lean` imports only `Core.lean`; it compiles in under a minute with the same three axioms.
The reductions `conjecture_1_1.R1.H2.R1` and the pending `conjecture_1_1.R1.H2.R2` bound a row from below
by p/a − a; `row_near_quotient` gives ⌊p/a⌋ − (a − 1)/2, which is more than p/a − (a + 1)/2.

## Checking

The four site modules are the files `reductions/Arxiv.2501.03234.conjecture_1_1.R1.lean`,
`…R1.H2.R1.lean`, `…R2.lean` and `…R2.H1.R1.lean` of `lefttosolve2/open-math-agents`, saved as
`OMAReductions/R_Arxiv_2501_03234_conjecture_1_1_R1.lean` and so on. They import
`FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS`, so they are built in a checkout of
google-deepmind/formal-conjectures (Lean 4.33.1). With `LEAN_PATH` set to that project's path plus
a folder `OUT` that holds `OMAReductions/` and `OMADisproof/`:

```sh
for m in OMAReductions/R_Arxiv_2501_03234_conjecture_1_1_R1 OMAReductions/R_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1 \
         OMAReductions/R_Arxiv_2501_03234_conjecture_1_1_R2 OMAReductions/R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1 \
         OMADisproof/Core OMADisproof/Chunks1 OMADisproof/Chunks2 OMADisproof/Chunks3 OMADisproof/Chunks4; do
  lean -j1 --root=OUT -o OUT/$m.olean OUT/$m.lean
done
lean -j1 --root=OUT OUT/OMADisproof/Main.lean
lean -j1 --root=OUT OUT/OMADisproof/RowBound.lean     # needs Core only
```

Here this took 30 minutes on one core of a two-core machine (Core 1 minute, each chunk file 6 to 8 minutes, Main 1 minute), almost all of it in the kernel, about 2.8 ms per row. Every file compiles without errors; the four chunk files have no module docstring, which gives a style warning and nothing else.
The chunks are split over four files because one process that checks all 188 chunks grows beyond
6 GB of memory; a single file with the same declarations is equivalent, but needs a machine with
more memory, and was not checked here.
