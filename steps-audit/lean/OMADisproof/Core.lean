import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1

/-!
# The step `Arxiv.2501.03234.conjecture_1_1.R1.H2.R1.H2` is false

The step says that for every prime `p = 2n+1 ≥ 100000` the odd rows `2k+1` with
`⌊√n⌋ < k < n` of the theta-sum table have total at least `(⌊√n⌋+1)^2`:
`(⌊√n⌋+1)^2 ≤ ∑_{⌊√n⌋ < k < n} ∑_{0 < j < p} (-1)^⌊(2k+1)j/p⌋`.

It fails at `n = 375374`, `p = 750749` (a prime with `p + 1 = 2·3·5³·7·11·13`):
there `⌊√n⌋ = 612`, the bound is `613^2 = 375769`, but the rows sum to `313068`.
(It also fails at `p = 810809`, with `810808/2 = 405404`, sum `357888 < 637^2 = 405769`.)

The sum has about `2.8·10^11` terms, so it is not evaluated directly. Each row
`G a b = ∑_{0<j<b} (-1)^⌊aj/b⌋` is evaluated by a Euclid-type recursion that uses
only lemmas proved in this file or already merged on the site:
* `F_step` (Euclid step) and `F_even` (even numerators give zero), from
  `OMA.R_Arxiv_2501_03234_conjecture_1_1_R2`;
* `hardy_reciprocity`, from `OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1`;
* periodicity, shift and reflection identities proved below.
The evaluator `ev` returns `none` when its fuel runs out; `ev_sound` shows that every value it
returns is the true sum, and the kernel then evaluates the 374761 rows (`decide +kernel`).
Independent checks of the numbers (two C programs that share no code: an `O(log p)` floor-sum
evaluation per row, and a direct count of the `j` with odd `⌊aj/p⌋`) agree with the value
computed here.
-/

open Finset

namespace OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2 (F_step F_even refl_gen)

/-- `G a b = ∑_{1 ≤ j < b} (-1)^⌊a j / b⌋`. -/
def G (a b : ℕ) : ℤ := ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b)

/-- `H h k = ∑_{1 ≤ j < k} (-1)^(j + ⌊h j / k⌋)`, minus Hardy's sum `S(h,k)`. -/
def H (h k : ℕ) : ℤ := ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + h * j / k)

lemma neg_one_pow_add_two_mul (x y : ℕ) : (-1 : ℤ) ^ (x + 2 * y) = (-1 : ℤ) ^ x := by
  rw [pow_add, pow_mul]; simp

lemma G_of_le_one {a b : ℕ} (hb : b ≤ 1) : G a b = 0 := by
  unfold G; rw [Finset.Ico_eq_empty (by omega)]; simp

lemma H_of_le_one {h k : ℕ} (hk : k ≤ 1) : H h k = 0 := by
  unfold H; rw [Finset.Ico_eq_empty (by omega)]; simp

lemma G_one {b : ℕ} (hb : 1 ≤ b) : G 1 b = (b : ℤ) - 1 := by
  unfold G
  have h1 : ∀ j ∈ Ico 1 b, (-1 : ℤ) ^ (1 * j / b) = 1 := by
    intro j hj
    rw [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    Nat.cast_sub hb, Nat.cast_one]

/-- Splitting `a = (a mod 2b) + 2b·q` changes `⌊a j / b⌋` by the even number `2 q j`. -/
lemma div_mod_two (a b j : ℕ) (hb : 0 < b) :
    a * j / b = a % (2 * b) * j / b + 2 * (a / (2 * b) * j) := by
  have h1 : a * j = a % (2 * b) * j + b * (2 * (a / (2 * b) * j)) := by
    have := Nat.mod_add_div a (2 * b)
    calc a * j = (a % (2 * b) + 2 * b * (a / (2 * b))) * j := by rw [this]
      _ = a % (2 * b) * j + b * (2 * (a / (2 * b) * j)) := by ring
  rw [h1, Nat.add_mul_div_left _ _ hb]

lemma G_mod (a b : ℕ) (hb : 0 < b) : G a b = G (a % (2 * b)) b := by
  unfold G
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_mod_two a b j hb, neg_one_pow_add_two_mul]

lemma H_mod (h k : ℕ) (hk : 0 < k) : H h k = H (h % (2 * k)) k := by
  unfold H
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_mod_two h k j hk, ← add_assoc, neg_one_pow_add_two_mul]

/-- `⌊(b + h) j / b⌋ = j + ⌊h j / b⌋`. -/
lemma div_shift (r b j : ℕ) (hb : 0 < b) (hrb : b ≤ r) :
    r * j / b = (r - b) * j / b + j := by
  have h1 : r * j = (r - b) * j + b * j := by
    rw [← add_mul, Nat.sub_add_cancel hrb]
  rw [h1, Nat.add_mul_div_left _ _ hb]

lemma G_shift {r b : ℕ} (hb : 0 < b) (hrb : b ≤ r) : G r b = H (r - b) b := by
  unfold G H
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_shift r b j hb hrb, add_comm]

lemma H_shift {r k : ℕ} (hk : 0 < k) (hrk : k ≤ r) : H r k = G (r - k) k := by
  unfold G H
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [div_shift r k j hk hrk, show j + ((r - k) * j / k + j) = (r - k) * j / k + 2 * j by ring,
    neg_one_pow_add_two_mul]

/-- For odd coprime `h, k` the reflection `j ↦ k - j` reverses every sign, so `H h k = 0`. -/
lemma H_odd_odd {h k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) (hh : Odd h) (hko : Odd k) :
    H h k = 0 := by
  unfold H
  have hr : ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + h * j / k) =
      ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ ((k - j) + h * (k - j) / k) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ) ^ (j + h * j / k)) 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  have hneg : ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ ((k - j) + h * (k - j) / k) =
      - ∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + h * j / k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mem_Ico] at hj
    have hnd : ¬ k ∣ j * h := by
      intro hd
      have : k ∣ j := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hd
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have := refl_gen k j h hk hnd (by omega)
    obtain ⟨t, ht⟩ := hh
    obtain ⟨u, hu⟩ := hko
    have e : (k - j) + h * (k - j) / k + 1 + (j + h * j / k) = 2 * (t + u + 1) := by
      rw [mul_comm h (k - j), mul_comm h j]; omega
    rw [neg_one_pow_eq_pow_mod_two (n := (k - j) + h * (k - j) / k),
      neg_one_pow_eq_pow_mod_two (n := j + h * j / k)]
    have hc : ((k - j) + h * (k - j) / k) % 2 = 0 ∧ (j + h * j / k) % 2 = 1 ∨
        ((k - j) + h * (k - j) / k) % 2 = 1 ∧ (j + h * j / k) % 2 = 0 := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  linarith [hr, hneg]

/-- Hardy's reciprocity `S(h,k) + S(k,h) = 1`, in terms of `H = -S`. -/
lemma H_recip {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k)
    (hodd : Odd (h + k)) : H h k = -1 - H k h := by
  have := OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1.hardy_reciprocity hh hk hcop hodd
  unfold H
  simp only [pow_succ, mul_neg, mul_one, Finset.sum_neg_distrib] at this
  linarith

lemma cop_mod_left {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime a (b % a) := by
  unfold Nat.Coprime at *
  rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact h

lemma cop_mod_two {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime (a % (2 * b)) b := by
  have e : a % (2 * b) + (2 * (a / (2 * b))) * b = a := by
    have := Nat.mod_add_div a (2 * b); linarith [this]
  have := (Nat.coprime_add_mul_right_left (a % (2 * b)) b (2 * (a / (2 * b))))
  rw [e] at this
  exact this.mp h

lemma two_not_dvd_of_cop {h k : ℕ} (hcop : Nat.Coprime h k) (h2 : 2 ∣ h) (k2 : 2 ∣ k) : False := by
  have := Nat.dvd_gcd h2 k2
  rw [Nat.Coprime.gcd_eq_one hcop] at this
  omega

/-- Fuel-bounded Euclid evaluator: tag `false` computes `G a b`, tag `true` computes `H a b`,
for coprime arguments. It returns `none` when the fuel runs out. -/
def ev : ℕ → Bool → ℕ → ℕ → Option ℤ
  | 0, _, _, _ => none
  | fuel+1, false, a, b =>
    if b ≤ 1 then some 0
    else if a = 1 then some ((b : ℤ) - 1)
    else if a < b then
      if a % 2 = 0 then some 0
      else (ev fuel false a (b % a)).map (fun v => ((b / a : ℕ) : ℤ) + v)
    else
      if a % (2*b) < b then ev fuel false (a % (2*b)) b else ev fuel true (a % (2*b) - b) b
  | fuel+1, true, h, k =>
    if k ≤ 1 then some 0
    else if h < k then
      if (h + k) % 2 = 0 then some 0
      else (ev fuel true k h).map (fun v => -1 - v)
    else
      if h % (2*k) < k then ev fuel true (h % (2*k)) k else ev fuel false (h % (2*k) - k) k

/-- The value that `ev` computes for each tag. -/
def val : Bool → ℕ → ℕ → ℤ
  | false => G
  | true => H

theorem ev_sound : ∀ (fuel : ℕ) (t : Bool) (a b : ℕ) (v : ℤ), ev fuel t a b = some v →
    Nat.Coprime a b → val t a b = v := by
  intro fuel
  induction fuel with
  | zero => intro t a b v hev _; simp [ev] at hev
  | succ fuel ih =>
    intro t a b v hev hcop
    cases t with
    | false =>
      show G a b = v
      simp only [ev] at hev
      split_ifs at hev with hb1 ha1 hab ha2
      · simp at hev; rw [← hev, G_of_le_one hb1]
      · simp at hev; rw [← hev, ha1, G_one (b := b) (by omega)]
      · simp at hev; rw [← hev]
        exact F_even a b (by omega) hcop (Nat.even_iff.mpr ha2)
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hev
        have hpos : 0 < a := by omega
        have hrem : 1 ≤ b % a := by
          by_contra hz
          have hz' : b % a = 0 := by omega
          have hd : a ∣ b := Nat.dvd_of_mod_eq_zero hz'
          have hg : Nat.gcd a b = a := Nat.gcd_eq_left hd
          rw [Nat.Coprime.gcd_eq_one hcop] at hg
          omega
        have hw' : G a (b % a) = w := ih false a (b % a) w hw (cop_mod_left hcop)
        unfold G at hw' ⊢
        rw [F_step a b hpos hrem, if_pos (Nat.odd_iff.mpr (by omega)), hw']
      · have hw' : G (a % (2 * b)) b = v := ih false (a % (2 * b)) b v hev (cop_mod_two hcop)
        rw [G_mod a b (by omega), hw']
      · have hcop' : Nat.Coprime (a % (2 * b) - b) b :=
          (Nat.coprime_sub_self_left (by omega)).mpr (cop_mod_two hcop)
        have hw' : H (a % (2 * b) - b) b = v := ih true (a % (2 * b) - b) b v hev hcop'
        rw [G_mod a b (by omega), G_shift (r := a % (2 * b)) (b := b) (by omega) (by omega), hw']
    | true =>
      show H a b = v
      simp only [ev] at hev
      split_ifs at hev with hk1 hhk hpar
      · simp at hev; rw [← hev, H_of_le_one hk1]
      · simp at hev; rw [← hev]
        have hho : a % 2 = 1 := by
          by_contra hne
          exact two_not_dvd_of_cop hcop (Nat.dvd_of_mod_eq_zero (by omega))
            (Nat.dvd_of_mod_eq_zero (by omega))
        exact H_odd_odd (by omega) hcop (Nat.odd_iff.mpr hho) (Nat.odd_iff.mpr (by omega))
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp hev
        have hpos : 0 < a := by
          by_contra hz
          have ha0 : a = 0 := by omega
          rw [ha0, Nat.coprime_zero_left] at hcop
          omega
        have hw' : H b a = w := ih true b a w hw (Nat.Coprime.symm hcop)
        rw [H_recip hpos (by omega) hcop (Nat.odd_iff.mpr (by omega)), hw']
      · have hw' : H (a % (2 * b)) b = v := ih true (a % (2 * b)) b v hev (cop_mod_two hcop)
        rw [H_mod a b (by omega), hw']
      · have hcop' : Nat.Coprime (a % (2 * b) - b) b :=
          (Nat.coprime_sub_self_left (by omega)).mpr (cop_mod_two hcop)
        have hw' : G (a % (2 * b) - b) b = v := ih false (a % (2 * b) - b) b v hev hcop'
        rw [H_mod a b (by omega), H_shift (r := a % (2 * b)) (k := b) (by omega) (by omega), hw']

/-- Sum of the rows `2k+1`, `lo ≤ k < lo + cnt`, at modulus `p`. -/
def rowsum (p : ℕ) : ℕ → ℕ → Option ℤ
  | _, 0 => some 0
  | lo, cnt+1 => match ev 200 false (2*lo+1) p, rowsum p (lo+1) cnt with
    | some v, some w => some (v + w)
    | _, _ => none

lemma cop_row {p k : ℕ} (hp : p.Prime) (hk : 2 * k + 1 < p) : Nat.Coprime (2 * k + 1) p := by
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)

theorem rowsum_sound (p : ℕ) (hp : p.Prime) : ∀ (cnt lo : ℕ) (v : ℤ), rowsum p lo cnt = some v →
    2 * (lo + cnt) ≤ p → ∑ k ∈ Ico lo (lo + cnt), G (2 * k + 1) p = v := by
  intro cnt
  induction cnt with
  | zero => intro lo v h _; simp [rowsum] at h; simp [h]
  | succ cnt ih =>
    intro lo v h hle
    simp only [rowsum] at h
    rcases hev : ev 200 false (2 * lo + 1) p with _ | v1 <;> rw [hev] at h
    · simp at h
    · rcases hrs : rowsum p (lo + 1) cnt with _ | w <;> rw [hrs] at h
      · simp at h
      · simp at h
        have h1 : G (2 * lo + 1) p = v1 := ev_sound 200 false (2 * lo + 1) p v1 hev (cop_row hp (by omega))
        have h2 := ih (lo + 1) w hrs (by omega)
        rw [Finset.sum_eq_sum_Ico_succ_bot (show lo < lo + (cnt + 1) by omega), h1,
          show lo + (cnt + 1) = lo + 1 + cnt by ring, h2, h]

/-- Balanced splitting, so that the kernel never recurses deeply. -/
def treesum (p : ℕ) : ℕ → ℕ → ℕ → Option ℤ
  | 0, lo, cnt => rowsum p lo cnt
  | d+1, lo, cnt => match treesum p d lo (cnt / 2), treesum p d (lo + cnt / 2) (cnt - cnt / 2) with
    | some v, some w => some (v + w)
    | _, _ => none

theorem treesum_sound (p : ℕ) (hp : p.Prime) : ∀ (d lo cnt : ℕ) (v : ℤ),
    treesum p d lo cnt = some v → 2 * (lo + cnt) ≤ p →
    ∑ k ∈ Ico lo (lo + cnt), G (2 * k + 1) p = v := by
  intro d
  induction d with
  | zero => intro lo cnt v h hle; exact rowsum_sound p hp cnt lo v h hle
  | succ d ih =>
    intro lo cnt v h hle
    simp only [treesum] at h
    rcases h1 : treesum p d lo (cnt / 2) with _ | v1 <;> rw [h1] at h
    · simp at h
    · rcases h2 : treesum p d (lo + cnt / 2) (cnt - cnt / 2) with _ | w <;> rw [h2] at h
      · simp at h
      · simp at h
        have e1 := ih lo (cnt / 2) v1 h1 (by omega)
        have e2 := ih (lo + cnt / 2) (cnt - cnt / 2) w h2 (by omega)
        rw [← Finset.sum_Ico_consecutive _ (show lo ≤ lo + cnt / 2 by omega)
          (show lo + cnt / 2 ≤ lo + cnt by omega), e1,
          show lo + cnt = lo + cnt / 2 + (cnt - cnt / 2) by omega, e2, h]


theorem prime_750749 : Nat.Prime 750749 := by norm_num

lemma sum_split {f : ℕ → ℤ} {a b c : ℕ} {x y : ℤ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∑ k ∈ Ico a b, f k = x) (h2 : ∑ k ∈ Ico b c, f k = y) :
    ∑ k ∈ Ico a c, f k = x + y := by
  rw [← Finset.sum_Ico_consecutive f hab hbc, h1, h2]


end OMA.D_Arxiv_2501_03234_conjecture_1_1_R1_H2_R1_H2

