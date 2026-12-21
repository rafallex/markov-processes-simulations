/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Odds

/-!
# Bruss's `1/e` lower bound for the odds theorem

If the odds of all the events add up to at least `1`, the odds rule wins with probability at
least `1/e`, whatever the individual probabilities are (Bruss, 2003). The secretary
problem's value tends to `1/e`, so the constant cannot be improved.

* `exp_neg_r_le`: `e^{-r_k} ≤ 1 - p_k`, from `1 + r ≤ e^r`;
* `exp_neg_R_le_Q`: so `e^{-R(t)} ≤ Q(t)`;
* `exp_neg_one_le_W`: with `s` the odds threshold and `R' = R(s + 1) < 1 ≤ r_s + R'`, the win
  probability is `Q(s + 1) (r_s + R') / (1 + r_s) ≥ e^{-R'} / (2 - R') ≥ 1/e`;
* `prob_odds_rule_ge_inv_e`: the same bound for the odds rule's win probability, which by
  `odds_theorem` is the best any rule can do.

The bound needs every `p_k < 1`. (The secretary problem has `p_0 = 1`; its value tends to
`1/e`, which `Asymptotic.lean` proves.) Without `Σ r_k ≥ 1` the bound fails: for small
`p_k` the win probability is close to `R e^{-R}`.
-/

open Finset

namespace Secretary.Odds

variable {p : ℕ → ℝ} {n : ℕ}

lemma one_sub_mul_one_add_r {k : ℕ} (hlt : p k < 1) : (1 - p k) * (1 + r p k) = 1 := by
  have hq : 1 - p k ≠ 0 := by linarith
  unfold r
  rw [mul_add, mul_div_cancel₀ _ hq]
  ring

/-- `e^{-r_k} ≤ 1 - p_k`. -/
lemma exp_neg_r_le {k : ℕ} (hlt : p k < 1) : Real.exp (-r p k) ≤ 1 - p k := by
  have hq : 0 < 1 - p k := by linarith
  have h : 1 + r p k ≤ Real.exp (r p k) := by linarith [Real.add_one_le_exp (r p k)]
  have hE : Real.exp (-r p k) * Real.exp (r p k) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-r p k) = Real.exp (-r p k) * ((1 - p k) * (1 + r p k)) := by
        rw [one_sub_mul_one_add_r hlt, mul_one]
    _ ≤ Real.exp (-r p k) * ((1 - p k) * Real.exp (r p k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hq.le) (Real.exp_pos _).le
    _ = (Real.exp (-r p k) * Real.exp (r p k)) * (1 - p k) := by ring
    _ = 1 - p k := by rw [hE, one_mul]

/-- `e^{-R(t)} ≤ Q(t)`. -/
lemma exp_neg_R_le_Q (hlt : ∀ k, p k < 1) (t : ℕ) : Real.exp (-R p n t) ≤ Q p n t := by
  unfold Q R
  rw [← sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ exp_neg_r_le (hlt j)

/-- **Bruss's bound.** If the odds add up to at least `1`, the odds threshold rule wins with
probability at least `1/e`. -/
theorem exp_neg_one_le_W (h0 : ∀ k, 0 ≤ p k) (hlt : ∀ k, p k < 1) (hR : 1 ≤ R p n 0) :
    Real.exp (-1) ≤ W p n (oddsThreshold p n) := by
  have h1 : ∀ k, p k ≤ 1 := fun k ↦ (hlt k).le
  set s := oddsThreshold p n with hs
  have hRs : 1 ≤ R p n s := Nat.findGreatest_spec (P := fun s ↦ 1 ≤ R p n s) (Nat.zero_le n) hR
  have hsn : s < n := by
    by_contra h
    have : R p n s = 0 := by simp [R, Ico_eq_empty_of_le (not_lt.mp h)]
    linarith
  have hR' : R p n (s + 1) < 1 :=
    not_le.mp (Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (by omega))
  have hb0 : 0 ≤ R p n (s + 1) := sum_nonneg fun j _ ↦ r_nonneg h0 h1 j
  have ha0 : 0 ≤ r p s := r_nonneg h0 h1 s
  have hab1 : 1 ≤ r p s + R p n (s + 1) := by rwa [← R_succ hsn]
  have hq := exp_neg_R_le_Q (n := n) hlt (s + 1)
  -- `e^{-R'} ≥ e^{-1} (2 - R')`, from `e^y ≥ 1 + y` at `y = 1 - R'`.
  have hq2 : Real.exp (-1) * (2 - R p n (s + 1)) ≤ Q p n (s + 1) := by
    have he : Real.exp (-R p n (s + 1)) = Real.exp (-1) * Real.exp (1 - R p n (s + 1)) := by
      rw [← Real.exp_add]; ring_nf
    have hy := Real.add_one_le_exp (1 - R p n (s + 1))
    calc Real.exp (-1) * (2 - R p n (s + 1))
        ≤ Real.exp (-1) * Real.exp (1 - R p n (s + 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = Real.exp (-R p n (s + 1)) := he.symm
      _ ≤ Q p n (s + 1) := hq
  -- `(2 - R')(r_s + R') ≥ 1 + r_s`, since `(1 - R')(r_s + R' - 1) ≥ 0`.
  have hab : 1 + r p s ≤ (2 - R p n (s + 1)) * (r p s + R p n (s + 1)) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - R p n (s + 1))
      (by linarith : (0 : ℝ) ≤ r p s + R p n (s + 1) - 1)]
  have k1 : Real.exp (-1) * (1 + r p s) ≤ Q p n (s + 1) * (r p s + R p n (s + 1)) :=
    calc Real.exp (-1) * (1 + r p s)
        ≤ Real.exp (-1) * ((2 - R p n (s + 1)) * (r p s + R p n (s + 1))) :=
          mul_le_mul_of_nonneg_left hab (Real.exp_pos _).le
      _ = (Real.exp (-1) * (2 - R p n (s + 1))) * (r p s + R p n (s + 1)) := by ring
      _ ≤ Q p n (s + 1) * (r p s + R p n (s + 1)) :=
          mul_le_mul_of_nonneg_right hq2 (by linarith)
  have hP : 0 ≤ 1 - p s := by linarith [hlt s]
  calc Real.exp (-1) = Real.exp (-1) * ((1 - p s) * (1 + r p s)) := by
        rw [one_sub_mul_one_add_r (hlt s), mul_one]
    _ = (1 - p s) * (Real.exp (-1) * (1 + r p s)) := by ring
    _ ≤ (1 - p s) * (Q p n (s + 1) * (r p s + R p n (s + 1))) :=
        mul_le_mul_of_nonneg_left k1 hP
    _ = W p n s := by
        rw [W_eq_Q_mul_R fun j _ ↦ hlt j, Q_succ hsn, R_succ hsn]
        ring

/-- The odds rule, which no rule beats (`odds_theorem`), wins with probability at least
`1/e` when the odds add up to at least `1`. -/
theorem prob_odds_rule_ge_inv_e (h0 : ∀ k, 0 ≤ p k) (hlt : ∀ k, p k < 1)
    (hR : 1 ≤ R p n 0) :
    Real.exp (-1) ≤ prob p n (Wins (thresholdRule n (oddsThreshold p n))) := by
  rw [prob_congr fun _ ↦ wins_thresholdRule_iff, prob_winThreshold]
  exact exp_neg_one_le_W h0 hlt hR

end Secretary.Odds
