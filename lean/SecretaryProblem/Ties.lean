/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib.NumberTheory.Padics.PadicNorm
import SecretaryProblem.ExactRank
import SecretaryProblem.Monotone

/-!
# Picking the k-th best item: all ties for `k ≤ 3`

`ExactRank.lean` shows that `p(k, n + 1) ≤ p(k, n)`, that equality can happen, and that it cannot
happen when `n` is small compared with `k ^ 2`. This file finds all ties for the three best ranks.

* `bestProb_one_eq_iff`: `p(1, n + 1) = p(1, n)` only for `n = 2`;
* `bestProb_two_eq_iff`: `p(2, n + 1) = p(2, n)` exactly for odd `n`;
* `bestProb_three_eq_iff`: `p(3, n + 1) = p(3, n)` only for `n = 4`;
* `bestProb_diag_eq_iff`: `p(k + 1, n + 1) = p(k, n)` exactly if `p(j, n + 1) = p(j, n)`, where
  `j = n + 1 - k`. So the ties of the second inequality are the mirror images.

**The idea.** For `k = 1` a tie forces a sum `1/a + 1/(a + 1) + ⋯ + 1/b` to be `1`, and for `k = 3`
it forces such a sum to be `1/2`. The largest power of `2` dividing one of the numbers `a, …, b`
divides only one of them, so it survives in the denominator of the sum (`exists_padicNorm_H`).
That leaves only `1/1 = 1` and `1/2 = 1/2`.

For `k = 3` the sum appears as follows. Near the end it is right to take every item that is second
or third best so far. The value of this rule is explicit (`val_late`), and going backwards it stays
optimal until the third best so far is no longer worth taking. This happens where
`1/(m - 1) + ⋯ + 1/(n - 2)` passes `1/2`. There the place of a worthless new item decides what to
do, unless the sum is exactly `1/2`.

**Earlier work.** The case `k = 1`, with the same argument about powers of `2`, is Theorem 5.1 of
F. T. Bruss, *Odds-theorem and monotonicity*, Math. Appl. 47 (2019). The case `k = 2` follows from
the known formula for `p(2, n)`; Bayón, Fortuny Ayuso, Grau, Oller-Marcén and Ruiz, *The
Best-or-Worst and the Postdoc problems*, J. Comb. Optim. 35 (2018), note the same ties for picking
the best or the worst item, where the chance is twice as large. For `k = 3` the optimal rule, with
the threshold at `1/2`, and the value `val_late` are due to Lin, Hsiau and Yao (Section 2 of the
paper cited in `ExactRank.lean`). That a sum of consecutive reciprocals is `1` or `1/2` only if it
has a single term is a special case of Theorem 2 of P. Erdős and I. Niven, *Some properties of
partial sums of the harmonic series*, Bull. Amer. Math. Soc. 52 (1946).
-/

open Finset

namespace Secretary

/-! ### Sums of consecutive reciprocals -/

/-- The sum of `1/j` for `a ≤ j < n` has 2-adic norm `2 ^ e`, where `2 ^ e` is the largest power of
`2` that divides one of these `j`. -/
lemma exists_padicNorm_H {a n : ℕ} (ha : 1 ≤ a) (h : a < n) :
    ∃ e : ℕ, (∀ c ∈ Ico a n, ¬ 2 ^ (e + 1) ∣ c) ∧
      padicNorm 2 (∑ j ∈ Ico a n, 1 / (j : ℚ)) = 2 ^ e := by
  classical
  let P : ℕ → Prop := fun e ↦ ∃ c ∈ Ico a n, 2 ^ e ∣ c
  have hP0 : P 0 := ⟨a, mem_Ico.mpr ⟨le_rfl, h⟩, by simp⟩
  have hbd : ∀ e, P e → e ≤ n := by
    rintro e ⟨c, hc, hd⟩
    have h1 := Nat.le_of_dvd (by have := (mem_Ico.mp hc).1; omega) hd
    have h2 := Nat.lt_two_pow_self (n := e)
    have := (mem_Ico.mp hc).2
    omega
  obtain ⟨c, hc, hd⟩ : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) hP0
  set e := Nat.findGreatest P n with he
  have hmax : ∀ c ∈ Ico a n, ¬ 2 ^ (e + 1) ∣ c := fun c hc hd ↦ by
    have := Nat.le_findGreatest (P := P) (hbd (e + 1) ⟨c, hc, hd⟩) ⟨c, hc, hd⟩
    omega
  -- `2 ^ e` divides only one of the numbers
  have key : ∀ x ∈ Ico a n, ∀ y ∈ Ico a n, 2 ^ e ∣ x → 2 ^ e ∣ y → x < y → False := by
    rintro x hx y hy ⟨u, rfl⟩ ⟨w, rfl⟩ hlt
    have hu : ¬ 2 ∣ u := fun ⟨t, ht⟩ ↦ hmax _ hx ⟨t, by rw [ht]; ring⟩
    have huw : u + 1 ≤ w := lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
    obtain ⟨t, ht⟩ : 2 ∣ u + 1 := by omega
    refine hmax (2 ^ e * (u + 1)) (mem_Ico.mpr ⟨?_, ?_⟩) ⟨t, by rw [ht]; ring⟩
    · exact (mem_Ico.mp hx).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ u))
    · exact (Nat.mul_le_mul_left _ huw).trans_lt (mem_Ico.mp hy).2
  have hnc : padicNorm 2 (1 / (c : ℚ)) = 2 ^ e := by
    obtain ⟨w, hw⟩ := hd
    have hodd : ¬ 2 ∣ w := fun ⟨t, ht⟩ ↦ hmax c hc ⟨t, by rw [hw, ht]; ring⟩
    have h1 : padicNorm 2 (w : ℚ) = 1 := (padicNorm.nat_eq_one_iff (p := 2) w).mpr hodd
    have h2 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
      simpa using padicNorm.padicNorm_p (p := 2) (by norm_num)
    have h3 : padicNorm 2 ((2 : ℚ) ^ e) = (2 ^ e)⁻¹ := by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ, padicNorm.mul, ih, h2, mul_inv]
    rw [padicNorm.div, padicNorm.one, hw]
    push_cast
    rw [padicNorm.mul, h1, h3]
    simp
  have hrest : padicNorm 2 (∑ j ∈ (Ico a n).erase c, 1 / (j : ℚ)) < 2 ^ e := by
    refine padicNorm.sum_lt' (fun j hj ↦ ?_) (by positivity)
    obtain ⟨hjc, hj⟩ := mem_erase.mp hj
    have hnd : ¬ 2 ^ e ∣ j := fun hdj ↦ by
      rcases lt_or_gt_of_ne hjc with hlt | hlt
      · exact key j hj c hc hdj hd hlt
      · exact key c hc j hj hd hdj hlt
    have h1 : (2 : ℚ) ^ (-e : ℤ) < padicNorm 2 (j : ℚ) := by
      by_contra hcon
      refine hnd ?_
      have := (padicNorm.dvd_iff_norm_le (p := 2) (n := e) (z := (j : ℤ))).mpr
        (by simpa using not_lt.mp hcon)
      exact_mod_cast this
    rw [padicNorm.div, padicNorm.one, one_div]
    rw [zpow_neg, zpow_natCast] at h1
    exact inv_lt_of_inv_lt₀ (by positivity) h1
  refine ⟨e, hmax, ?_⟩
  rw [← add_sum_erase _ _ hc, padicNorm.add_eq_max_of_ne (by rw [hnc]; exact hrest.ne'), hnc,
    max_eq_left hrest.le]

lemma H_cast (n a : ℕ) : H n a = ((∑ j ∈ Ico a n, 1 / (j : ℚ) : ℚ) : ℝ) := by
  unfold H; push_cast; rfl

/-- A sum of consecutive reciprocals is `1` only if it is `1/1`. -/
lemma H_ne_one {a n : ℕ} (ha : 1 ≤ a) (h : ¬ (a = 1 ∧ n = 2)) : H n a ≠ 1 := by
  intro h1
  rcases le_or_gt n a with hna | hna
  · simp [H, Ico_eq_empty_of_le hna] at h1
  obtain ⟨e, he, hn⟩ := exists_padicNorm_H ha hna
  rw [H_cast] at h1
  have h2 : (∑ j ∈ Ico a n, 1 / (j : ℚ)) = 1 := by exact_mod_cast h1
  rw [h2, padicNorm.one] at hn
  have he0 : e = 0 := by
    by_contra hc
    exact absurd hn (one_lt_pow₀ (by norm_num) hc).ne
  subst he0
  have hn1 : n = a + 1 := by
    by_contra hc
    have h3 := he a (mem_Ico.mpr ⟨le_rfl, hna⟩)
    have h4 := he (a + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    omega
  subst hn1
  rw [Nat.Ico_succ_singleton, sum_singleton, div_eq_one_iff_eq (by positivity)] at h2
  have : a = 1 := by exact_mod_cast h2.symm
  exact h ⟨this, by omega⟩

/-- A sum of consecutive reciprocals is `1/2` only if it is `1/2` itself. -/
lemma H_ne_half {a n : ℕ} (ha : 1 ≤ a) (h : ¬ (a = 2 ∧ n = 3)) : H n a ≠ 1 / 2 := by
  intro h1
  rcases le_or_gt n a with hna | hna
  · simp [H, Ico_eq_empty_of_le hna] at h1
  obtain ⟨e, he, hn⟩ := exists_padicNorm_H ha hna
  rw [H_cast] at h1
  have h2 : (∑ j ∈ Ico a n, 1 / (j : ℚ)) = 1 / 2 := by
    have : ((∑ j ∈ Ico a n, 1 / (j : ℚ) : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by
      rw [h1]; norm_num
    exact_mod_cast this
  have h3 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    simpa using padicNorm.padicNorm_p (p := 2) (by norm_num)
  rw [h2, padicNorm.div, padicNorm.one, h3, one_div, inv_inv] at hn
  have he1 : e = 1 := by
    have : (2 : ℚ) ^ 1 = 2 ^ e := by rw [pow_one]; exact hn
    exact (pow_right_injective₀ (by norm_num) (by norm_num) this).symm
  subst he1
  have hn3 : n ≤ a + 3 := by
    by_contra hc
    have h4 := he a (mem_Ico.mpr ⟨by omega, by omega⟩)
    have h5 := he (a + 1) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have h6 := he (a + 2) (mem_Ico.mpr ⟨by omega, by omega⟩)
    have h7 := he (a + 3) (mem_Ico.mpr ⟨by omega, by omega⟩)
    omega
  have ha0 : (0 : ℚ) < a := by exact_mod_cast ha
  have ha6 : a ≤ 6 := by
    have h4 : (∑ j ∈ Ico a n, 1 / (j : ℚ)) ≤ ∑ _j ∈ Ico a n, 1 / (a : ℚ) :=
      sum_le_sum fun j hj ↦ one_div_le_one_div_of_le ha0 (by exact_mod_cast (mem_Ico.mp hj).1)
    rw [h2, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div,
      div_le_div_iff₀ (by norm_num) ha0] at h4
    have h5 : ((n - a : ℕ) : ℚ) ≤ 3 := by exact_mod_cast (show n - a ≤ 3 by omega)
    have h6 : (a : ℚ) ≤ 6 := by linarith
    exact_mod_cast h6
  obtain ⟨i, rfl⟩ : ∃ i, n = a + 1 + i := ⟨n - a - 1, by omega⟩
  have hi : i ≤ 2 := by omega
  interval_cases a <;> interval_cases i <;>
    first
    | exact h ⟨rfl, rfl⟩
    | norm_num [sum_Ico_eq_sum_range, sum_range_succ] at h2

lemma H_mul_le {a n : ℕ} (ha : 1 ≤ a) (h : a ≤ n) : H n a * a ≤ n - a := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : H n a ≤ ∑ _j ∈ Ico a n, 1 / (a : ℝ) :=
    sum_le_sum fun j hj ↦ one_div_le_one_div_of_le ha0 (by exact_mod_cast (mem_Ico.mp hj).1)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, le_div_iff₀ ha0, Nat.cast_sub h] at h1
  exact h1

lemma le_H_mul {a b : ℕ} (ha : 1 ≤ a) (h : a ≤ b + 1) (hb : 1 ≤ b) :
    (b : ℝ) + 1 - a ≤ H (b + 1) a * b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∑ _j ∈ Ico a (b + 1), 1 / (b : ℝ) ≤ H (b + 1) a := by
    refine sum_le_sum fun j hj ↦ ?_
    have h2 := mem_Ico.mp hj
    exact one_div_le_one_div_of_le (by exact_mod_cast ha.trans h2.1)
      (by exact_mod_cast Nat.lt_succ_iff.mp h2.2)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_iff₀ hb0, Nat.cast_sub h] at h1
  push_cast at h1
  exact h1

/-! ### The best item -/

/-- The optimal chance for the best item drops strictly, except from `n = 2` to `n = 3`. -/
theorem v_one_succ_lt {n : ℕ} (hn : 1 ≤ n) (h2 : n ≠ 2) : v (n + 1) 1 < v n 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [v_one_eq_winProb, v_one_eq_winProb]
  have hlt := tstar_lt (n := n + 1) (by omega)
  rcases Nat.eq_zero_or_pos (tstar (n + 1)) with h0 | hpos
  · refine lt_of_lt_of_le ?_ (winProb_le_tstar n 0)
    rw [h0, winProb_eq (Nat.zero_le _), winProb_eq (Nat.zero_le _), ite_eq_left rfl,
      ite_eq_left rfl]
    push_cast
    exact one_div_lt_one_div_of_lt hn0 (by linarith)
  · set s := tstar (n + 1)
    have hsn : s ≤ n := by omega
    rw [winProb_succ hpos hsn]
    have ha0 : (0 : ℝ) < (s : ℝ) / (n + 1) := by positivity
    have ha1 : (s : ℝ) / (n + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast hlt
    have hd : (winProb n s - winProb n (s - 1)) * n = H n s - 1 := by
      rw [winProb_eq hsn, winProb_eq (by omega), ite_eq_right (show s ≠ 0 by omega)]
      rcases Nat.eq_or_lt_of_le (show 1 ≤ s from hpos) with h1 | h1
      · rw [← h1, ite_eq_left rfl]
        field_simp
        push_cast
        ring
      · have hs0 : ((s - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show s - 1 ≠ 0 by omega)
        have hc : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show s = s - 1 + 1 by omega)
        rw [ite_eq_right (by omega), H_eq_add (show s - 1 < n by omega),
          show s - 1 + 1 = s by omega, hc]
        field_simp
        ring
    have hne : winProb n s ≠ winProb n (s - 1) := fun he ↦ by
      rw [he, sub_self, zero_mul] at hd
      exact H_ne_one hpos (fun h ↦ h2 h.2) (sub_eq_zero.mp hd.symm)
    have h1 := winProb_le_tstar n (s - 1)
    have h3 := winProb_le_tstar n s
    rcases lt_or_gt_of_ne hne with h4 | h4
    · have := mul_lt_mul_of_pos_left (h4.trans_le h1) (sub_pos.mpr ha1)
      have := mul_le_mul_of_nonneg_left h1 ha0.le
      linarith
    · have := mul_lt_mul_of_pos_left (h4.trans_le h3) ha0
      have := mul_le_mul_of_nonneg_left h3 (sub_pos.mpr ha1).le
      linarith

namespace ExactRank

/-- `p(1, n + 1) = p(1, n)` only for `n = 2`. -/
theorem bestProb_one_eq_iff {n : ℕ} (hn : 1 ≤ n) : bestProb 1 (n + 1) = bestProb 1 n ↔ n = 2 := by
  have e : ∀ m, 1 ≤ m → bestProb 1 m = v m 1 := fun m hm ↦ val_best hm
  rw [e _ hn, e _ (by omega)]
  constructor
  · intro h
    by_contra h2
    exact (v_one_succ_lt hn h2).ne h
  · rintro rfl
    exact v_three.trans v_two.symm

/-! ### The second best item -/

/-- `p(2, n + 1) = p(2, n)` exactly for odd `n`. -/
theorem bestProb_two_eq_iff {n : ℕ} (hn : 2 ≤ n) : bestProb 2 (n + 1) = bestProb 2 n ↔ Odd n := by
  constructor
  · intro h
    by_contra hodd
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    have h1 := val_second (n := m + m) hn
    have h2 := val_second (n := m + m + 1) (by omega)
    rw [show (m + m) / 2 = m by omega] at h1
    rw [show (m + m + 1) / 2 = m by omega] at h2
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    change val (fun r ↦ if r = 1 then 1 else 0) (m + m + 1) 0 =
      val (fun r ↦ if r = 1 then 1 else 0) (m + m) 0 at h
    rw [h1, h2, div_eq_div_iff] at h
    · push_cast at h
      nlinarith [mul_pos (show (0 : ℝ) < m by linarith) (show (0 : ℝ) < m by linarith)]
    · push_cast; exact (mul_pos (by linarith) (by linarith)).ne'
    · push_cast; exact (mul_pos (by linarith) (by linarith)).ne'
  · rintro ⟨m, rfl⟩
    exact (bestProb_two_tie (by omega)).symm

/-! ### The third best item -/

/-- The other case of `min_le_term`: one goes on if the new item is among those seen, and stops if
it is not. -/
lemma min_le_term' {q : ℕ → ℝ} {d k : ℕ} (hg : 0 ≤ gap q d (k + 1)) (r : ℕ) :
    min (((k : ℝ) + 1) * (val q d k - shift (pay q d k) r))
      (d * (pay q (d - 1) (k + 1) r - val q (d - 1) (k + 1))) ≤ term q d k r := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := mul_le_mul_of_nonneg_left (le_max_right (shift (pay q d k) r) (val q d k)) hk
  have h4 := mul_le_mul_of_nonneg_left
    (le_max_left (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1))) hd
  rw [term, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 + d), pay_shift, gap_eq,
    mul_sub, mul_sub]
  rcases le_total (((k : ℝ) + 1) * shift (pay q d k) r + d * pay q (d - 1) (k + 1) r)
    (((k : ℝ) + 1) * val q d k + d * val q (d - 1) (k + 1) - gap q d (k + 1)) with h | h
  · rw [max_eq_right h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

/-- `pay_third` without the denominator `n (n - 1) (n - 2)`; `s` is the number of worse items. -/
noncomputable def third (s : ℕ) (m d : ℝ) : ℝ :=
  match s with
  | 0 => m * d * (d - 1)
  | 1 => 2 * m * (m - 1) * d
  | 2 => m * (m - 1) * (m - 2)
  | _ => 0

/-- The chance that an item with `s` worse items among the first `m = ρ + s + 1` ends up as the
third worst of `n = N + 3`. -/
lemma pay_third (N : ℕ) : ∀ d ρ s, ρ + s + 1 + d = N + 3 →
    pay (only N) d (ρ + s + 1) ρ * (((N : ℝ) + 3) * (N + 2) * (N + 1)) =
      third s ((ρ : ℝ) + s + 1) d := by
  intro d
  induction d with
  | zero =>
    intro ρ s h
    rw [pay, only]
    rcases s with _ | _ | _ | s
    · rw [ite_eq_right (by omega)]; simp [third]
    · rw [ite_eq_right (by omega)]; simp [third]
    · obtain rfl : ρ = N := by omega
      rw [ite_eq_left rfl]; simp only [third]; push_cast; ring
    · rw [ite_eq_right (by omega)]; simp [third]
  | succ d ih =>
    intro ρ s h
    have h1 := ih (ρ + 1) s (by omega)
    have h2 := ih ρ (s + 1) (by omega)
    rw [show ρ + 1 + s + 1 = ρ + s + 1 + 1 by ring] at h1
    rw [show ρ + (s + 1) + 1 = ρ + s + 1 + 1 by ring] at h2
    have hm : (((ρ + s + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [pay_succ, div_mul_eq_mul_div, div_eq_iff hm]
    push_cast at h1 h2 ⊢
    rcases s with _ | _ | _ | s <;> simp only [third] at h1 h2 ⊢ <;> push_cast at h1 h2 ⊢
    · linear_combination ((ρ : ℝ) + 1) * h1 + h2
    · linear_combination ((ρ : ℝ) + 1) * h1 + 2 * h2
    · linear_combination ((ρ : ℝ) + 1) * h1 + 3 * h2
    · linear_combination ((ρ : ℝ) + 1) * h1 + ((s : ℝ) + 4) * h2

/-- The value of going on after `m` items, as long as the third worst so far is worth taking
from the next item on. -/
lemma val_late (N : ℕ) : ∀ d m, m + d = N + 3 → 2 ≤ m → (d = 0 ∨ H (N + 2) m ≤ 1 / 2) →
    val (only N) d m * (((N : ℝ) + 3) * (N + 2) * (N + 1)) =
      m * (m - 1) * (2 * (N + 1) * H (N + 2) (m - 1) - d) := by
  intro d
  induction d with
  | zero =>
    intro m h _ _
    obtain rfl : m = N + 3 := by omega
    simp [val, H]
  | succ d ih =>
    intro m h hm hH
    have hS : H (N + 2) m ≤ 1 / 2 := hH.resolve_left (by omega)
    have hV := ih (m + 1) (by omega) (by omega) (.inr ((H_antitone _ (Nat.le_succ m)).trans hS))
    rw [Nat.add_sub_cancel] at hV
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have p0 := pay_third N d (j + 2) 0 (by omega)
    have p1 := pay_third N d (j + 1) 1 (by omega)
    have p2 := pay_third N d j 2 (by omega)
    rw [show j + 2 + 0 + 1 = j + 2 + 1 by ring] at p0
    rw [show j + 1 + 1 + 1 = j + 2 + 1 by ring] at p1
    have hHe := H_eq_add (show j + 1 < N + 2 by omega)
    have hup := H_mul_le (show 1 ≤ j + 2 by omega) (show j + 2 ≤ N + 2 by omega)
    have hlow := le_H_mul (show 1 ≤ j + 2 by omega) (show j + 2 ≤ N + 1 + 1 by omega) (by omega)
    have hdr : (N : ℝ) = j + d := by
      have : ((j + 2 + (d + 1) : ℕ) : ℝ) = ((N + 3 : ℕ) : ℝ) := by rw [h]
      push_cast at this; linarith
    have hS0 := H_nonneg (N + 2) (j + 2)
    set S := H (N + 2) (j + 2) with hSdef
    set c : ℝ := ((N : ℝ) + 3) * (N + 2) * (N + 1) with hc
    have hc0 : 0 < c := by positivity
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    simp only [third] at p0 p1 p2
    push_cast at p0 p1 p2 hV hup hlow
    set V := val (only N) d (j + 2 + 1) with hVdef
    -- which of the three lowest ranks are worth taking
    have b2 : V ≤ pay (only N) d (j + 2 + 1) j := by
      refine le_of_mul_le_mul_right ?_ hc0
      rw [hV, p2, hdr]
      have : 0 ≤ ((j : ℝ) + 3) * (j + 2) * ((j + d + 1) * (1 - 2 * S)) :=
        mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
      linarith
    have b1 : V ≤ pay (only N) d (j + 2 + 1) (j + 1) := by
      refine le_of_mul_le_mul_right ?_ hc0
      rw [hV, p1, hdr]
      have h3 : 2 * ((j : ℝ) + d + 1) * S ≤ 3 * d := by
        rw [hdr] at hup
        rcases le_total ((j : ℝ) + d + 1) (3 * d) with h4 | h4
        · nlinarith
        · nlinarith
      have : 0 ≤ ((j : ℝ) + 3) * (j + 2) * (3 * d - 2 * ((j : ℝ) + d + 1) * S) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have b0 : pay (only N) d (j + 2 + 1) (j + 2) ≤ V := by
      refine le_of_mul_le_mul_right ?_ hc0
      rw [hV, p0, hdr]
      rw [hdr] at hlow
      have h3 : (d : ℝ) ≤ j + 1 := by nlinarith
      have h4 : (d : ℝ) * (j + d + 1) ≤ 2 * (j + 2) * (S * (j + d + 1)) := by nlinarith
      have : 0 ≤ ((j : ℝ) + 3) * (2 * (j + 2) * (S * (j + d + 1)) - d * (j + d + 1)) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    have b3 : ∀ r ∈ range j, max (pay (only N) d (j + 2 + 1) r) V = V := by
      intro r hr
      have hr' := mem_range.mp hr
      have p3 := pay_third N d r (j - r - 1 + 3) (by omega)
      rw [show r + (j - r - 1 + 3) + 1 = j + 2 + 1 by omega] at p3
      have : pay (only N) d (j + 2 + 1) r = 0 := by
        have h3 : pay (only N) d (j + 2 + 1) r * c = 0 := p3
        exact (mul_eq_zero.mp h3).resolve_right hc0.ne'
      rw [this]
      exact max_eq_right (val_nonneg _ _ _)
    have hsum := val_succ_mul (only N) d (j + 2)
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_congr rfl b3, sum_const, card_range,
      nsmul_eq_mul, max_eq_left b2, max_eq_left b1, max_eq_right b0] at hsum
    have hm0 : (((j + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hm0
    rw [show j + 2 - 1 = j + 1 by omega, hHe]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e1 : 1 / ((j + 1 : ℕ) : ℝ) * (j + 1) = 1 := by push_cast; field_simp
    generalize 1 / ((j + 1 : ℕ) : ℝ) = x at e1 ⊢
    change _ = _ * (2 * (N + 1) * (x + S) - _) * _
    push_cast at hsum ⊢
    rw [hdr] at hV ⊢
    linear_combination c * hsum + p2 + p1 + ((j : ℝ) + 1) * hV -
      2 * ((j : ℝ) + 2) * (j + 3) * (j + d + 1) * e1

/-- Third worst of `n = N + 3` items: one more item strictly lowers the chance if `n ≠ 4`. -/
lemma strict_third (N : ℕ) (hN : N ≠ 1) :
    val (only (N + 1)) (N + 4) 0 < val (only N) (N + 3) 0 := by
  classical
  have hex : ∃ a, H (N + 2) a ≤ 1 / 2 := ⟨N + 2, by simp [H]⟩
  obtain ⟨ha, hmin⟩ : H (N + 2) (Nat.find hex) ≤ 1 / 2 ∧
      ∀ b < Nat.find hex, 1 / 2 < H (N + 2) b :=
    ⟨Nat.find_spec hex, fun b hb ↦ not_le.mp (Nat.find_min hex hb)⟩
  have haN : Nat.find hex ≤ N + 2 := Nat.find_min' hex (by simp [H])
  set a := Nat.find hex
  have ha2 : 2 ≤ a := by
    by_contra hc
    have h1 := H_antitone (N + 2) (show a ≤ 1 by omega)
    have h2 := H_eq_add (show 1 < N + 2 by omega)
    have h3 := H_nonneg (N + 2) (1 + 1)
    norm_num at h2
    linarith
  have hlt : H (N + 2) a < 1 / 2 := lt_of_le_of_ne ha (H_ne_half (by omega) (by omega))
  have hgt := hmin (a - 1) (by omega)
  obtain ⟨j, hj⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, N = j + d := ⟨N - j, by omega⟩
  rw [hj] at hlt hgt ha
  have hdr : (N : ℝ) = j + d := by exact_mod_cast hd
  set c : ℝ := ((N : ℝ) + 3) * (N + 2) * (N + 1) with hc
  have hc0 : 0 < c := by positivity
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have vA := val_late N (d + 1) (j + 2) (by omega) (by omega) (.inr ha)
  have vB := val_late N d (j + 2 + 1) (by omega) (by omega)
    (.inr ((H_antitone _ (Nat.le_succ _)).trans ha))
  have pB := pay_third N d j 2 (by omega)
  rw [Nat.add_sub_cancel] at vB
  rw [show j + 2 - 1 = j + 1 by omega] at vA hgt
  simp only [third] at pB
  push_cast at vA vB pB
  have hA : shift (pay (only N) (d + 1) (j + 2)) j < val (only N) (d + 1) (j + 2) := by
    refine lt_of_mul_lt_mul_right ?_ hc0.le
    have e : shift (pay (only N) (d + 1) (j + 2)) j * c = (j + 2) * (j + 1) * j := by
      cases j with
      | zero => simp [shift]
      | succ i =>
        have p := pay_third N (d + 1) i 2 (by omega)
        simp only [third] at p
        change pay (only N) (d + 1) (i + 1 + 2) i * c = _
        rw [show i + 1 + 2 = i + 2 + 1 by ring, p]
        push_cast; ring
    rw [e, vA, hdr]
    have : 0 < ((j : ℝ) + 2) * (j + 1) * ((j + d + 1) * (2 * H (N + 2) (j + 1) - 1)) :=
      mul_pos (by positivity) (mul_pos (by positivity) (by linarith))
    linarith
  have hB : val (only N) d (j + 2 + 1) < pay (only N) d (j + 2 + 1) j := by
    refine lt_of_mul_lt_mul_right ?_ hc0.le
    rw [vB, pB, hdr]
    have : 0 < ((j : ℝ) + 3) * (j + 2) * ((j + d + 1) * (1 - 2 * H (N + 2) (j + 2))) :=
      mul_pos (by positivity) (mul_pos (by positivity) (by linarith))
    linarith
  have hg := gap_nonneg (only N) (d + 1) (j + 2 + 1)
  have hterm : 0 < term (only N) (d + 1) (j + 2) j := by
    refine lt_of_lt_of_le (lt_min ?_ ?_) (min_le_term' hg j)
    · exact mul_pos (by positivity) (sub_pos.mpr hA)
    · rw [Nat.add_sub_cancel]
      exact mul_pos (by positivity) (sub_pos.mpr hB)
  have hgap : 0 < gap (only N) (d + 1 + 1) (j + 2) := by
    have h1 : 0 < (((j + 2 : ℕ) : ℝ) + 1) * gap (only N) (d + 1 + 1) (j + 2) := by
      rw [gap_succ]
      exact hterm.trans_le (single_le_sum (f := term (only N) (d + 1) (j + 2))
        (fun i _ ↦ term_nonneg hg i) (mem_range.mpr (by omega)))
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1
  exact lt_of_gap_pos (gap_pos_zero N 2 (j + 2) (d + 1) (by omega) hgap)

/-- `p(3, n + 1) = p(3, n)` only for `n = 4`. -/
theorem bestProb_three_eq_iff {n : ℕ} (hn : 3 ≤ n) : bestProb 3 (n + 1) = bestProb 3 n ↔ n = 4 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have e1 := val_only_symm 2 N
  have e2 := val_only_symm 2 (N + 1)
  rw [show 2 + N + 1 = N + 3 by ring] at e1
  rw [show 2 + (N + 1) + 1 = N + 4 by ring] at e2
  change val (only 2) (N + 4) 0 = val (only 2) (N + 3) 0 ↔ _
  constructor
  · intro h
    by_contra h4
    rw [e1, e2] at h
    exact (strict_third N (by omega)).ne h
  · intro h
    obtain rfl : N = 1 := by omega
    norm_num [val, pay, only, sum_range_succ, max_def]

/-! ### The second inequality -/

/-- The `k`-th best is as hard to pick as the `k`-th worst. -/
theorem bestProb_symm {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bestProb k n = bestProb (n + 1 - k) n := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  rw [bestProb, bestProb, show K + N + 1 + 1 - (K + 1) - 1 = N by omega, Nat.add_sub_cancel]
  exact val_only_symm K N

/-- The ties of `p(k + 1, n + 1) ≤ p(k, n)` are the mirror images of those of
`p(j, n + 1) ≤ p(j, n)`. -/
theorem bestProb_diag_eq_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bestProb (k + 1) (n + 1) = bestProb k n ↔
      bestProb (n + 1 - k) (n + 1) = bestProb (n + 1 - k) n := by
  rw [bestProb_symm hk hkn, bestProb_symm (k := k + 1) (n := n + 1) (by omega) (by omega),
    show n + 1 + 1 - (k + 1) = n + 1 - k by omega]

end ExactRank

end Secretary
