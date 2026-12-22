/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Odds

/-!
# Bruss's `1/e` lower bound for the odds theorem

If the odds of all the events add up to at least `1`, the odds rule wins with probability at
least `1/e`, whatever the individual probabilities are (Bruss, 2003). The same holds when the
first event is certain, as in the secretary problem, and the constant cannot be improved.

* `exp_neg_r_le`: `e^{-r_k} ≤ 1 - p_k`, from `1 + r ≤ e^r`;
* `exp_neg_R_le_Q`: so `e^{-R(t)} ≤ Q(t)`;
* `exp_neg_one_le_W_of_crossing`: if `R' = R(s + 1) ≤ 1 ≤ r_s + R'`, the win probability with
  threshold `s` is `Q(s + 1) (r_s + R') / (1 + r_s) ≥ 1/e`, because
  `Q(s + 1) ≥ e^{-R'} ≥ (2 - R')/e`;
* `exp_neg_one_le_W`: the odds threshold is such a crossing point, or else event `0` is
  certain and stopping there wins with probability `Q(1) ≥ e^{-R(1)} > 1/e`;
* `prob_odds_rule_ge_inv_e`: the same bound for the odds rule's win probability, which by
  `odds_theorem` is the best any rule can do;
* `finite_odds_bound`, `unif_value`: for a fixed number `n` of events with total odds at least
  `1`, the smallest possible win probability of the odds rule is `(1 + 1/n)^{-n}`;
* `inv_e_optimal`: with `m + 1` events of probability `1/(m + 1)` the best win probability is
  `(1 + 1/m)^{-m}`, which tends to `1/e`. So no constant above `1/e` works.

Without `Σ r_k ≥ 1` or a certain event the bound fails: for small `p_k` the win probability is
close to `R e^{-R}`.
-/

open Finset Filter Topology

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
lemma exp_neg_R_le_Q {t : ℕ} (hlt : ∀ k, t ≤ k → p k < 1) : Real.exp (-R p n t) ≤ Q p n t := by
  unfold Q R
  rw [← sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le)
    fun j hj ↦ exp_neg_r_le (hlt j (mem_Ico.mp hj).1)

/-- The bound at a crossing point: if `R(s + 1) ≤ 1 ≤ R(s)` and no event from `s` on is
certain, the threshold `s` wins with probability at least `1/e`. -/
theorem exp_neg_one_le_W_of_crossing (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {s : ℕ}
    (hlt : ∀ k, s ≤ k → p k < 1) (hsn : s < n) (hRs : 1 ≤ R p n s) (hR' : R p n (s + 1) ≤ 1) :
    Real.exp (-1) ≤ W p n s := by
  have hb0 : 0 ≤ R p n (s + 1) := sum_nonneg fun j _ ↦ r_nonneg h0 h1 j
  have ha0 : 0 ≤ r p s := r_nonneg h0 h1 s
  have hab1 : 1 ≤ r p s + R p n (s + 1) := by rwa [← R_succ hsn]
  have hq := exp_neg_R_le_Q (n := n) (t := s + 1) fun j hj ↦ hlt j (by omega)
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
  have hP : 0 ≤ 1 - p s := by linarith [hlt s le_rfl]
  calc Real.exp (-1) = Real.exp (-1) * ((1 - p s) * (1 + r p s)) := by
        rw [one_sub_mul_one_add_r (hlt s le_rfl), mul_one]
    _ = (1 - p s) * (Real.exp (-1) * (1 + r p s)) := by ring
    _ ≤ (1 - p s) * (Q p n (s + 1) * (r p s + R p n (s + 1))) :=
        mul_le_mul_of_nonneg_left k1 hP
    _ = W p n s := by
        rw [W_eq_Q_mul_R fun j hj ↦ hlt j (mem_Ico.mp hj).1, Q_succ hsn, R_succ hsn]
        ring

/-- **Bruss's bound.** Suppose the odds add up to at least `1`, or event `0` is certain (its
odds are then infinite, which `r` does not record). Then the odds threshold rule wins with
probability at least `1/e`. -/
theorem exp_neg_one_le_W (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (hlt : ∀ k, 1 ≤ k → p k < 1)
    (hn : 1 ≤ n) (hR : p 0 = 1 ∨ 1 ≤ R p n 0) :
    Real.exp (-1) ≤ W p n (oddsThreshold p n) := by
  by_cases hc : p 0 = 1 ∧ R p n 1 < 1
  · -- Event `0` is certain and the rest is unlikely: stopping at once is already good enough.
    refine le_trans ?_ (W_le_W_oddsThreshold h0 h1 hlt 0)
    rw [W_succ (by omega), hc.1, one_mul, sub_self, zero_mul, add_zero]
    exact (Real.exp_le_exp.mpr (by linarith [hc.2])).trans (exp_neg_R_le_Q hlt)
  · obtain ⟨m, hmn, hm, hltm⟩ : ∃ m ≤ n, 1 ≤ R p n m ∧ ∀ k, m ≤ k → p k < 1 := by
      by_cases hp : p 0 = 1
      · exact ⟨1, hn, not_lt.mp fun h ↦ hc ⟨hp, h⟩, hlt⟩
      · refine ⟨0, Nat.zero_le n, hR.resolve_left hp, fun k _ ↦ ?_⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact lt_of_le_of_ne (h1 0) hp
        · exact hlt k hk
    have hms : m ≤ oddsThreshold p n := Nat.le_findGreatest hmn hm
    have hRs : 1 ≤ R p n (oddsThreshold p n) :=
      Nat.findGreatest_spec (P := fun s ↦ 1 ≤ R p n s) hmn hm
    have hsn : oddsThreshold p n < n := by
      by_contra h
      have : R p n (oddsThreshold p n) = 0 := by simp [R, Ico_eq_empty_of_le (not_lt.mp h)]
      linarith
    refine exp_neg_one_le_W_of_crossing h0 h1 (fun k hk ↦ hltm k (hms.trans hk)) hsn hRs ?_
    exact (not_le.mp (Nat.findGreatest_is_greatest (P := fun s ↦ 1 ≤ R p n s)
      (Nat.lt_succ_self _) hsn)).le

/-- The odds rule, which no rule beats (`odds_theorem`), wins with probability at least
`1/e` when the odds add up to at least `1` or event `0` is certain. -/
theorem prob_odds_rule_ge_inv_e (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (hn : 1 ≤ n) (hR : p 0 = 1 ∨ 1 ≤ R p n 0) :
    Real.exp (-1) ≤ prob p n (Wins (thresholdRule n (oddsThreshold p n))) := by
  rw [prob_congr fun _ ↦ wins_thresholdRule_iff, prob_winThreshold]
  exact exp_neg_one_le_W h0 h1 hlt hn hR

/-! ### The constant `1/e` is optimal -/

section Sharp

variable {m : ℕ}

/-- `m + 1` events, each with probability `1/(m + 1)`, so that each has odds `1/m`. -/
noncomputable def unif (m : ℕ) : ℕ → ℝ := fun _ ↦ 1 / (m + 1)

lemma unif_nonneg (k : ℕ) : 0 ≤ unif m k := by unfold unif; positivity

lemma unif_lt_one (hm : 1 ≤ m) (k : ℕ) : unif m k < 1 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold unif
  rw [div_lt_one (by positivity)]
  linarith

lemma r_unif (hm : 1 ≤ m) (j : ℕ) : r (unif m) j = 1 / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold r unif
  have : (1 : ℝ) - 1 / (m + 1) = m / (m + 1) := by field_simp; ring
  rw [this]
  field_simp

lemma R_unif (hm : 1 ≤ m) {s : ℕ} (hs : s ≤ m + 1) :
    R (unif m) (m + 1) s = ((m : ℝ) + 1 - s) / m := by
  unfold R
  rw [sum_congr rfl fun j _ ↦ r_unif hm j, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hs]
  push_cast
  ring

lemma oddsThreshold_unif (hm : 1 ≤ m) : oddsThreshold (unif m) (m + 1) = 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold oddsThreshold
  rw [Nat.findGreatest_eq_iff]
  refine ⟨by omega, fun _ ↦ ?_, fun k hk hkn ↦ ?_⟩
  · rw [R_unif hm (by omega), le_div_iff₀ hm0]
    push_cast; linarith
  · rw [R_unif hm hkn, le_div_iff₀ hm0]
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- With `m + 1` events of probability `1/(m + 1)`, the best win probability is
`((1 + 1/m)^m)⁻¹`. -/
lemma W_unif (hm : 1 ≤ m) :
    W (unif m) (m + 1) (oddsThreshold (unif m) (m + 1)) = ((1 + 1 / (m : ℝ)) ^ m)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hR : R (unif m) (m + 1) 1 = 1 := by
    rw [R_unif hm (by omega)]
    push_cast
    rw [add_sub_cancel_right, div_self hm0.ne']
  rw [oddsThreshold_unif hm, W_eq_Q_mul_R fun j _ ↦ unif_lt_one hm j, hR, mul_one, ← inv_pow]
  unfold Q unif
  rw [prod_const, Nat.card_Ico, Nat.add_sub_cancel]
  congr 1
  field_simp
  ring

/-- **The constant `1/e` is optimal.** For every `c > 1/e` there are independent events, none
certain and with odds adding up to at least `1`, for which every rule wins with probability
less than `c`. -/
theorem inv_e_optimal {c : ℝ} (hc : Real.exp (-1) < c) :
    ∃ (n : ℕ) (p : ℕ → ℝ), (∀ k, 0 ≤ p k) ∧ (∀ k, p k < 1) ∧ 1 ≤ R p n 0 ∧
      ∀ rule : StopRule n, Adapted rule → prob p n (Wins rule) < c := by
  have hlim : Tendsto (fun m : ℕ ↦ ((1 + 1 / (m : ℝ)) ^ m)⁻¹) atTop (𝓝 (Real.exp (-1))) := by
    rw [Real.exp_neg]
    exact (Real.tendsto_one_add_div_pow_exp 1).inv₀ (Real.exp_pos 1).ne'
  obtain ⟨m, hmc, hm⟩ := ((hlim.eventually_lt_const hc).and (eventually_ge_atTop 1)).exists
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m + 1, unif m, unif_nonneg, unif_lt_one hm, ?_, fun rule hrule ↦ ?_⟩
  · rw [R_unif hm (by omega), le_div_iff₀ hm0]
    push_cast; linarith
  · refine (prob_wins_le (m + 1) (unif m) unif_nonneg (fun k ↦ (unif_lt_one hm k).le)
      (fun k _ ↦ unif_lt_one hm k) rule hrule).trans_lt ?_
    rwa [W_unif hm]

end Sharp

/-! ### Sharp bound for a fixed number of trials (Allaart and Islas, Theorem 2.2) -/

/-- Keep just enough of the crossing trial's odds to make the total one.
The n factors are 1 before s, 2 − R(s+1) at s, and 1 + r_j after s. -/
private lemma crossing_product_le (hn : 0 < n) (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    {s : ℕ} (hs : s < n) (hb : R p n (s + 1) ≤ 1) :
    (2 - R p n (s + 1)) * (∏ j ∈ Ico (s + 1) n, (1 + r p j)) ≤
      (1 + 1 / (n : ℝ)) ^ n := by
  let a (j : ℕ) := if j < s then (0 : ℝ) else if j = s then 1 - R p n (s + 1) else r p j
  have ha : ∀ j ∈ Ico 0 n, 0 ≤ 1 + a j := by
    intro j _
    apply add_nonneg zero_le_one
    unfold a
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr hb
    · exact r_nonneg h0 h1 j
  have pre (j : ℕ) (hj : j ∈ Ico 0 s) : a j = 0 := by simp [a, (mem_Ico.mp hj).2]
  have post (j : ℕ) (hj : j ∈ Ico (s + 1) n) : a j = r p j := by
    have h : s < j := (mem_Ico.mp hj).1
    simp [a, h.not_gt, h.ne']
  have hsum : ∑ j ∈ Ico 0 n, a j = 1 := by
    rw [← sum_Ico_consecutive a (Nat.zero_le s) hs.le, sum_eq_zero pre, zero_add,
      sum_eq_sum_Ico_succ_bot hs, sum_congr rfl post]
    simp [a, R]
  have hg := Real.geom_mean_le_arith_mean (Ico 0 n) (fun _ ↦ 1)
    (fun j ↦ 1 + a j) (by simp) (by simp [hn]) ha
  simp only [Real.rpow_one, one_mul, sum_add_distrib, sum_const, Nat.card_Ico,
    Nat.sub_zero, nsmul_eq_mul, mul_one, hsum] at hg
  rw [add_div, div_self (by positivity)] at hg
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg ha) _) hg n
  rw [Real.rpow_inv_natCast_pow (prod_nonneg ha) hn.ne',
    ← prod_Ico_consecutive _ (Nat.zero_le s) hs.le,
    prod_eq_one (fun j hj ↦ by rw [pre j hj, add_zero]), one_mul,
    prod_eq_prod_Ico_succ_bot hs, prod_congr rfl (fun j hj ↦ congrArg (1 + ·) (post j hj)),
    show 1 + a s = 2 - R p n (s + 1) by simp [a]; ring] at hp
  exact hp

/-- At the crossing, decreasing the current odds to 1 − R(s+1) can only hurt.
The recursion for W works even when the current trial is certain. -/
private lemma crossing_value_ge (h1 : ∀ k, p k ≤ 1) (hlt : ∀ k, 1 ≤ k → p k < 1)
    {s : ℕ} (hs : s < n) (hc : p s = 1 ∨ 1 ≤ R p n s) (hb : R p n (s + 1) ≤ 1) :
    Q p n (s + 1) ≤ (2 - R p n (s + 1)) * W p n s := by
  have h : 0 ≤ p s - (1 - p s) * (1 - R p n (s + 1)) := by
    by_cases he : p s = 1
    · simp [he]
    have hr := hc.resolve_left he
    rw [R_succ hs, r] at hr
    have hd : 0 < 1 - p s := sub_pos.mpr (lt_of_le_of_ne (h1 s) he)
    have := (le_div_iff₀ hd).mp (sub_le_iff_le_add.mpr hr)
    linarith
  rw [W_succ hs, W_eq_Q_mul_R (fun j hj ↦ hlt j (by have := (mem_Ico.mp hj).1; omega))]
  have hq : 0 ≤ Q p n (s + 1) := (Q_pos hlt (by omega)).le
  linarith only [mul_nonneg hq (mul_nonneg (sub_nonneg.mpr hb) h)]

/-- The sharp finite bound, also allowing a certain first event as in the secretary problem. -/
theorem finite_odds_bound_W (hn : 0 < n) (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (hR : p 0 = 1 ∨ 1 ≤ R p n 0) :
    ((1 + 1 / (n : ℝ)) ^ n)⁻¹ ≤ W p n (oddsThreshold p n) := by
  let s := oddsThreshold p n
  have hc : p s = 1 ∨ 1 ≤ R p n s := by
    by_cases h : s = 0
    · rwa [h]
    · exact .inr (Nat.findGreatest_of_ne_zero (P := fun t ↦ 1 ≤ R p n t) rfl h)
  have hs : s < n := by
    by_contra! h
    rcases hc with he | hr
    · exact (hlt s (by omega)).ne he
    · norm_num [R, Ico_eq_empty_of_le h] at hr
  have hb : R p n (s + 1) ≤ 1 :=
    (not_le.mp (Nat.findGreatest_is_greatest (P := fun t ↦ 1 ≤ R p n t)
      (Nat.lt_succ_self s) hs)).le
  have hv := crossing_value_ge h1 hlt hs hc hb
  have hw : 0 ≤ W p n s := by
    exact nonneg_of_mul_nonneg_right ((Q_pos hlt (by omega)).le.trans hv) (by linarith)
  have ht : ∀ j ∈ Ico (s + 1) n, p j < 1 :=
    fun j hj ↦ hlt j (by have := (mem_Ico.mp hj).1; omega)
  let d := ∏ j ∈ Ico (s + 1) n, (1 + r p j)
  have hd : 0 ≤ d := prod_nonneg fun j _ ↦ add_nonneg zero_le_one (r_nonneg h0 h1 j)
  rw [inv_le_iff_one_le_mul₀' (by positivity)]
  calc 1 = Q p n (s + 1) * d := by
        unfold Q d
        rw [← prod_mul_distrib]
        exact (prod_eq_one fun j hj ↦ one_sub_mul_one_add_r (ht j hj)).symm
    _ ≤ (2 - R p n (s + 1)) * W p n s * d := mul_le_mul_of_nonneg_right hv hd
    _ = (2 - R p n (s + 1)) * d * W p n s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (crossing_product_le hn h0 h1 hs hb) hw

/-- If the total odds are at least one, the odds rule wins with probability
at least (1 + 1/n)⁻ⁿ. Equal probabilities 1/(n+1) attain it (`unif_value`). -/
theorem finite_odds_bound (hn : 0 < n) (h0 : ∀ k, 0 ≤ p k) (hlt : ∀ k, p k < 1)
    (hR : 1 ≤ R p n 0) :
    ((1 + 1 / (n : ℝ)) ^ n)⁻¹ ≤
      prob p n (Wins (thresholdRule n (oddsThreshold p n))) := by
  rw [prob_congr fun _ ↦ wins_thresholdRule_iff, prob_winThreshold]
  exact finite_odds_bound_W hn h0 (fun k ↦ (hlt k).le) (fun k _ ↦ hlt k) (.inr hR)

/-- With `n` events of probability `1/(n + 1)`, each remaining event adds odds `1/n`. -/
theorem unif_tail_odds {n : ℕ} (hn : 0 < n) (s : ℕ) :
    R (unif n) n s = ((n - s : ℕ) : ℝ) / n := by
  simp [R, r_unif hn, nsmul_eq_mul, div_eq_mul_inv]

/-- Their total odds are exactly `1`, so the odds rule takes the first success. -/
theorem unif_threshold_at_one {n : ℕ} (hn : 0 < n) :
    oddsThreshold (unif n) n = 0 := by
  have h := Nat.findGreatest_spec (P := fun s ↦ 1 ≤ R (unif n) n s)
    (Nat.zero_le n) (by rw [unif_tail_odds hn, Nat.sub_zero, div_self (by positivity)])
  rw [unif_tail_odds hn, le_div_iff₀ (by positivity), one_mul] at h
  change (n : ℝ) ≤ ((n - oddsThreshold (unif n) n : ℕ) : ℝ) at h
  have : n ≤ n - oddsThreshold (unif n) n := by exact_mod_cast h
  omega

/-- These equal probabilities attain the bound of `finite_odds_bound`. -/
theorem unif_value {n : ℕ} (hn : 0 < n) :
    prob (unif n) n (Wins (thresholdRule n (oddsThreshold (unif n) n))) =
      ((1 + 1 / (n : ℝ)) ^ n)⁻¹ := by
  rw [odds_theorem_value (fun j _ ↦ unif_lt_one hn j), unif_threshold_at_one hn,
    unif_tail_odds hn, Nat.sub_zero, div_self (by positivity), mul_one]
  have h : 1 - 1 / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
    field_simp
    ring
  unfold Q unif
  rw [prod_const, Nat.card_Ico, Nat.sub_zero, h, inv_pow]

end Secretary.Odds
