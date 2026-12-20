/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Optimal

/-!
# Remark 3.2: the threshold is about `n/e`

The tail `H n t = 1/t + … + 1/(n-1)` sits between two logarithms (for `1 ≤ t ≤ n`; the upper
bound needs `t ≥ 2`):

`log (n/t) ≤ H n t ≤ log ((n-1)/(t-1))`.

From this:

* `tstar_bounds`: `n/e - 1 ≤ t* ≤ n/e + 1`;
* `tendsto_tstar_div`: `t*/n → 1/e`, the limit in Remark 3.2;
* `tendsto_v_one`: the optimal win probability also tends to `1/e` (the report does not
  state this limit).

By direct computation, `tstar_100` and `v_100_bounds`: for `n = 100` (Figure 1 of the
report), `t* = 37`, and the optimal win probability is between `0.371` and `0.3711`.
-/

open Finset Filter Topology

namespace Secretary

/-! ### Logarithm bounds for `1/j` -/

lemma log_succ_sub_log_le {j : ℝ} (hj : 0 < j) : Real.log (j + 1) - Real.log j ≤ 1 / j := by
  rw [← Real.log_div (by positivity) hj.ne']
  have h := Real.log_le_sub_one_of_pos (x := (j + 1) / j) (by positivity)
  have e : (j + 1) / j - 1 = 1 / j := by rw [div_sub_one hj.ne']; ring
  linarith

lemma inv_le_log_sub_log_pred {j : ℝ} (hj : 1 < j) :
    1 / j ≤ Real.log j - Real.log (j - 1) := by
  have h0 : 0 < j - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (x := (j - 1) / j) (by positivity)
  rw [Real.log_div h0.ne' (by linarith)] at h
  have e : (j - 1) / j - 1 = -(1 / j) := by rw [div_sub_one (by linarith)]; ring
  linarith

lemma H_succ {n t : ℕ} (htn : t ≤ n) : H (n + 1) t = H n t + 1 / n := by
  unfold H
  rw [sum_Ico_succ_top htn]

/-- `log (n/t) ≤ H n t`. -/
theorem log_le_H {t : ℕ} (ht : 1 ≤ t) :
    ∀ n, t ≤ n → Real.log n - Real.log t ≤ H n t := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [H_succ hm]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have := log_succ_sub_log_le hm0
    push_cast
    linarith

/-- `H n t ≤ log ((n-1)/(t-1))`. -/
theorem H_le_log {t : ℕ} (ht : 2 ≤ t) :
    ∀ n, t ≤ n → H n t ≤ Real.log ((n : ℝ) - 1) - Real.log ((t : ℝ) - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [H_succ hm]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have := inv_le_log_sub_log_pred hm1
    push_cast
    rw [add_sub_cancel_right]
    linarith

/-! ### The threshold is about `n/e` -/

/-- `n/e ≤ t* + 1`. -/
theorem div_exp_le_tau {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) / Real.exp 1 ≤ tau n := by
  have h1 := one_le_tau n
  have hlog := log_le_H h1 n (tau_le hn)
  have hH := H_tau_le_one n
  have htau : (0 : ℝ) < tau n := by exact_mod_cast (show 0 < tau n by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ (Real.exp_pos 1)]
  have : Real.log n ≤ Real.log (tau n * Real.exp 1) := by
    rw [Real.log_mul htau.ne' (Real.exp_pos 1).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff hn' (by positivity)).mp this

/-- `t* ≤ (n-1)/e + 1`. -/
theorem tstar_le {n : ℕ} (hn : 1 ≤ n) :
    (tstar n : ℝ) ≤ ((n : ℝ) - 1) / Real.exp 1 + 1 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases hs : tstar n ≤ 1
  · have : (tstar n : ℝ) ≤ 1 := by exact_mod_cast hs
    have : 0 ≤ ((n : ℝ) - 1) / Real.exp 1 := by positivity
    linarith
  · push Not at hs
    have hlt := tstar_lt hn
    have hH : 1 < H n (tstar n) :=
      one_lt_H_of_lt_tau (by omega) (by rw [tau_eq_tstar_add_one]; omega)
    have hlog := H_le_log (t := tstar n) (by omega) n hlt.le
    have hs1 : (0 : ℝ) < (tstar n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ tstar n := by exact_mod_cast (show 2 ≤ tstar n by omega)
      linarith
    have hn2 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (tstar n : ℝ) < n := by exact_mod_cast hlt
      linarith
    have hl : Real.log (((tstar n : ℝ) - 1) * Real.exp 1) < Real.log ((n : ℝ) - 1) := by
      rw [Real.log_mul hs1.ne' (Real.exp_pos 1).ne', Real.log_exp]
      linarith
    have hm := (Real.log_lt_log_iff (by positivity) hn2).mp hl
    have : (tstar n : ℝ) - 1 < ((n : ℝ) - 1) / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos 1)]
      exact hm
    linarith

/-- **Remark 3.2.** `n/e - 1 ≤ t* ≤ n/e + 1`. -/
theorem tstar_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / Real.exp 1 - 1 ≤ tstar n ∧ (tstar n : ℝ) ≤ (n : ℝ) / Real.exp 1 + 1 := by
  constructor
  · have := div_exp_le_tau hn
    rw [tau_eq_tstar_add_one] at this
    push_cast at this
    linarith
  · have := tstar_le hn
    rw [sub_div] at this
    have : 0 ≤ 1 / Real.exp 1 := by positivity
    linarith

/-- `|t*/n - 1/e| ≤ 1/n`. -/
lemma tstar_div_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Real.exp 1)⁻¹ - 1 / (n : ℝ) ≤ (tstar n : ℝ) / n ∧
      (tstar n : ℝ) / n ≤ (Real.exp 1)⁻¹ + 1 / (n : ℝ) := by
  obtain ⟨h1, h2⟩ := tstar_bounds hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e1 : ((Real.exp 1)⁻¹ - 1 / (n : ℝ)) * n = (n : ℝ) / Real.exp 1 - 1 := by
    field_simp
  have e2 : ((Real.exp 1)⁻¹ + 1 / (n : ℝ)) * n = (n : ℝ) / Real.exp 1 + 1 := by
    field_simp
  constructor
  · rw [le_div_iff₀ hn', e1]; exact h1
  · rw [div_le_iff₀ hn', e2]; exact h2

/-- **Remark 3.2.** `t*/n → 1/e`. -/
theorem tendsto_tstar_div :
    Tendsto (fun n : ℕ => (tstar n : ℝ) / n) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc : Tendsto (fun _ : ℕ => (Real.exp 1)⁻¹) atTop (𝓝 (Real.exp 1)⁻¹) :=
    tendsto_const_nhds
  have hlo : Tendsto (fun n : ℕ => (Real.exp 1)⁻¹ - 1 / (n : ℝ)) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
    simpa using hc.sub h0
  have hhi : Tendsto (fun n : ℕ => (Real.exp 1)⁻¹ + 1 / (n : ℝ)) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
    simpa using hc.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (tstar_div_bounds hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (tstar_div_bounds hn).2

/-! ### The optimal win probability tends to `1/e` -/

/-- `t*/n ≤ v(1) ≤ t*/n + 1/n`. -/
lemma v_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    (tstar n : ℝ) / n ≤ v n 1 ∧ v n 1 ≤ (tstar n : ℝ) / n + 1 / n := by
  rw [v_one_eq hn]
  split_ifs with h0
  · constructor <;> simp [h0]
  · have h1 : 1 ≤ tstar n := Nat.one_le_iff_ne_zero.mpr h0
    have hlt := tstar_lt hn
    have hH : 1 < H n (tstar n) :=
      one_lt_H_of_lt_tau h1 (by rw [tau_eq_tstar_add_one]; omega)
    have hle : H n (tstar n + 1) ≤ 1 := H_le_one_of_tau_le (by rw [tau_eq_tstar_add_one])
    have hs : (0 : ℝ) < tstar n := by exact_mod_cast (show 0 < tstar n by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hpos : 0 ≤ (tstar n : ℝ) / n := by positivity
    constructor
    · have := mul_le_mul_of_nonneg_left hH.le hpos
      linarith
    · rw [H_eq_add hlt, mul_add]
      have e1 : (tstar n : ℝ) / n * (1 / tstar n) = 1 / n := by field_simp
      have e2 := mul_le_mul_of_nonneg_left hle hpos
      linarith

/-- Beyond Remark 3.2: the optimal win probability `v(1)` also tends to `1/e`. -/
theorem tendsto_v_one : Tendsto (fun n : ℕ => v n 1) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hhi : Tendsto (fun n : ℕ => (tstar n : ℝ) / n + 1 / (n : ℝ)) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
    simpa using tendsto_tstar_div.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_tstar_div hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (v_one_bounds hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (v_one_bounds hn).2

/-- The same limit for the win probability of the threshold rule with threshold `t*`. -/
theorem tendsto_winProb_tstar :
    Tendsto (fun n : ℕ => winProb n (tstar n)) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have : (fun n : ℕ => winProb n (tstar n)) = fun n => v n 1 := by
    funext n
    exact u_threshold_tstar 1 le_rfl
  rw [this]
  exact tendsto_v_one

/-! ### Figure 1: `n = 100` -/

lemma H_100_38 : H 100 38 ≤ 1 := by
  unfold H
  rw [sum_Ico_eq_sum_range]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

lemma H_100_37 : 1 < H 100 37 := by
  unfold H
  rw [sum_Ico_eq_sum_range]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

/-- For `n = 100` the optimal rule rejects the first `37` items and then accepts the first
candidate (`t* = 37`), as in Figure 1. -/
theorem tstar_100 : tstar 100 = 37 := by
  have h1 : tstar 100 < 38 := (H_le_one_iff (by norm_num)).mp H_100_38
  have h2 : ¬ tstar 100 < 37 := fun h =>
    absurd ((H_le_one_iff (by norm_num)).mpr h) (not_le.mpr H_100_37)
  omega

theorem v_100 : v 100 1 = 37 / 100 * H 100 37 := by
  rw [v_one_eq (by norm_num), tstar_100]
  norm_num

/-- For `n = 100` the optimal win probability is `0.3710…`. -/
theorem v_100_bounds : 0.371 < v 100 1 ∧ v 100 1 < 0.3711 := by
  rw [v_100]
  unfold H
  rw [sum_Ico_eq_sum_range]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

end Secretary
