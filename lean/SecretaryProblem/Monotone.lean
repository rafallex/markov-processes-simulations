/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Asymptotic

/-!
# More items never help: the win probability decreases to `1/e`

`Asymptotic.lean` proves that the optimal win probability `v(1)` tends to `1/e`. This file
proves that it never increases with the number of items, so `1/e` is also a lower bound: the
optimal rule picks the best of `n` items with probability at least `1/e` for *every* `n`.

* `winProb_succ`: remove the worst of `n + 1` items. It is among the `s` observed items with
  probability `s/(n + 1)`, and removing it does not change whether the rule wins, so the win
  probability for `n + 1` items and threshold `s` is a weighted average of those for `n` items
  with thresholds `s - 1` and `s`. (The proof here is algebraic, from `winProb_eq`.)
* `v_one_antitone`: hence `v(1)` never increases with `n`;
* `inv_e_le_v_one`: and `1/e ≤ v(1)` for every `n ≥ 1`.

The decrease is not strict: both `n = 2` and `n = 3` give `1/2` (`v_two`, `v_three`).
-/

open Finset Filter Topology

namespace Secretary

/-- The win probability of a threshold rule with `n + 1` items is a weighted average of two
win probabilities with `n` items. -/
theorem winProb_succ {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    winProb (n + 1) s = (s : ℝ) / (n + 1) * winProb n (s - 1) +
      (1 - (s : ℝ) / (n + 1)) * winProb n s := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hH : H (n + 1) s = H n s + 1 / n := by
    unfold H; rw [sum_Ico_succ_top hsn]
  rw [winProb_eq (by omega), winProb_eq (by omega), winProb_eq hsn, ite_eq_right (by omega),
    ite_eq_right (show s ≠ 0 by omega), hH]
  push_cast
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, ite_true, Nat.cast_one]
    field_simp
    ring
  · have hs0 : ((s - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show s - 1 ≠ 0 by omega)
    rw [ite_eq_right (by omega), H_eq_add (show s - 1 < n by omega),
      show s - 1 + 1 = s by omega]
    have hc : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show s = s - 1 + 1 by omega)
    rw [hc]
    field_simp
    ring

lemma v_one_eq_winProb (n : ℕ) : v n 1 = winProb n (tstar n) :=
  (u_threshold_tstar 1 le_rfl).symm

/-- One more item never helps. -/
theorem v_one_succ_le {n : ℕ} (hn : 1 ≤ n) : v (n + 1) 1 ≤ v n 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [v_one_eq_winProb, v_one_eq_winProb]
  have hlt := tstar_lt (n := n + 1) (by omega)
  rcases Nat.eq_zero_or_pos (tstar (n + 1)) with h0 | hpos
  · refine le_trans ?_ (winProb_le_tstar n 0)
    rw [h0, winProb_eq (Nat.zero_le _), winProb_eq (Nat.zero_le _), ite_eq_left rfl,
      ite_eq_left rfl]
    push_cast
    exact one_div_le_one_div_of_le hn0 (by linarith)
  · set s := tstar (n + 1)
    rw [winProb_succ hpos (by omega)]
    have ha0 : (0 : ℝ) ≤ (s : ℝ) / (n + 1) := by positivity
    have ha1 : (s : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hlt.le
    have h1 := mul_le_mul_of_nonneg_left (winProb_le_tstar n (s - 1)) ha0
    have h2 := mul_le_mul_of_nonneg_left (winProb_le_tstar n s) (sub_nonneg.mpr ha1)
    linarith

/-- **Monotonicity.** The optimal win probability never increases with the number of items. -/
theorem v_one_antitone {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : v n 1 ≤ v m 1 := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (v_one_succ_le (hm.trans hn)).trans ih

/-- **A bound for every `n`.** The optimal rule picks the best of `n` items with probability at
least `1/e`, however many items there are. -/
theorem inv_e_le_v_one {n : ℕ} (hn : 1 ≤ n) : (Real.exp 1)⁻¹ ≤ v n 1 :=
  le_of_tendsto tendsto_v_one
    ((eventually_ge_atTop n).mono fun _ hk ↦ v_one_antitone hn hk)

/-- For `n = 2` the optimal win probability is `1/2` … -/
lemma v_two : v 2 1 = 1 / 2 := by
  have h : tstar 2 = 0 := by
    have := (H_le_one_iff (n := 2) (t := 1) le_rfl).mp (by norm_num [H, sum_Ico_eq_sum_range])
    omega
  rw [v_one_eq (by norm_num), h]
  norm_num

/-- … and for `n = 3` it is `1/2` again, so the decrease in `v_one_antitone` is not strict. -/
lemma v_three : v 3 1 = 1 / 2 := by
  have h1 : tstar 3 < 2 :=
    (H_le_one_iff (by norm_num)).mp (by norm_num [H, sum_Ico_eq_sum_range])
  have h2 : ¬ tstar 3 < 1 := fun h ↦ absurd ((H_le_one_iff le_rfl).mpr h)
    (by norm_num [H, sum_Ico_eq_sum_range, sum_range_succ])
  rw [v_one_eq (by norm_num), show tstar 3 = 1 by omega]
  norm_num [H, sum_Ico_eq_sum_range, sum_range_succ]

end Secretary
