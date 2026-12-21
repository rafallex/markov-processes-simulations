/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.RankReward

/-!
# Picking the best or the worst item

Now we win if the item we stop at is the best *or* the worst of all `n` items (Bayón, Fortuny
Ayuso, Grau, Oller-Marcén and Ruiz, 2018). `RankReward.lean` turns this into a recursion for
the optimal value, and this file solves the recursion, without counting any permutations.

* `pay_extreme`: an item that is the best or the worst of the first `m ≥ 2` items stays so with
  probability `m/n`, and any other item never wins;
* `val_extreme`: the optimal win probability is `2 ⌊n/2⌋ ⌈n/2⌉ / (n (n - 1))`, exactly twice
  the optimal probability of picking the second best item (`val_extreme_eq_two_mul`);
* `best_or_worst_optimal`: the statement for rules;
* `extremeRule_optimal`: an explicit optimal rule: reject the first `⌊n/2⌋` items, then take
  the first one that is the best or the worst so far;
* `tendsto_extreme`: the limit is `1/2`.
-/

open Finset Filter Topology

namespace Secretary

/-- The reward: `1` for the best item (rank `0`) and for the worst one (rank `n - 1`). -/
noncomputable def extreme (n r : ℕ) : ℝ := if r = 0 ∨ r + 1 = n then 1 else 0

lemma pay_extreme {n : ℕ} (hn : 2 ≤ n) : ∀ d m r, 2 ≤ m → m + d = n → r < m →
    pay (extreme n) d m r = if r = 0 ∨ r + 1 = m then (m : ℝ) / n else 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  intro d
  induction d with
  | zero =>
    rintro m r - rfl -
    rw [Nat.add_zero] at hn0
    simp only [pay, extreme, Nat.add_zero, div_self hn0]
  | succ d ih =>
    intro m r hm hd hr
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    rw [pay, ih (m + 1) (r + 1) (by omega) (by omega) (by omega),
      ih (m + 1) r (by omega) (by omega) (by omega)]
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [ite_eq_right (by omega), ite_eq_left (.inl rfl), ite_eq_left (.inl rfl)]
      push_cast
      field_simp
      ring
    · by_cases h : r + 1 = m
      · rw [ite_eq_left (.inr (by omega)), ite_eq_right (by omega), ite_eq_left (.inr h)]
        have : (r : ℝ) + 1 = m := by exact_mod_cast h
        rw [this]
        push_cast
        field_simp
        ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        simp

/-- The first item is the best or the worst with probability `2/n`. -/
lemma pay_extreme_one {n d : ℕ} (hn : 2 ≤ n) (hd : 1 + d = n) :
    pay (extreme n) d 1 0 = 2 / n := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [pay, pay_extreme hn e 2 1 le_rfl (by omega) (by omega),
    pay_extreme hn e 2 0 le_rfl (by omega) (by omega)]
  norm_num

lemma sum_extreme {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    ∑ r ∈ range (k + 1), (if r = 0 ∨ r + 1 = k + 1 then x else y) = 2 * x + (k - 1) * y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ, sum_range_succ', ite_eq_left (.inl rfl), ite_eq_left (.inr rfl),
    sum_congr rfl fun r hr ↦ ite_eq_right (by have := mem_range.mp hr; omega), sum_const,
    card_range, nsmul_eq_mul]
  push_cast
  ring

/-- Before the middle, waiting one step longer does not change the bound. -/
lemma bound_succ_of_lt {n k : ℕ} (h : 2 * k < n) :
    bound n (k + 1) = ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) := by
  unfold bound
  split_ifs with h'
  · rcases (show n = 2 * k + 1 ∨ n = 2 * k + 2 by omega) with rfl | rfl
    · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; ring
    · rw [show (2 * k + 2) / 2 = k + 1 by omega]
  · rfl

/-- The recursion is solved by twice the bound of the postdoc problem. -/
lemma val_extreme_aux {n : ℕ} (hn : 2 ≤ n) : ∀ d k, 1 ≤ k → k + d = n →
    val (extreme n) d k = 2 * bound n k / (n * (n - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  intro d
  induction d with
  | zero =>
    rintro k - rfl
    rw [Nat.add_zero, val, bound, ite_eq_left (by omega)]
    simp
  | succ d ih =>
    intro k hk hd
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hB : 0 ≤ 2 * bound n (k + 1) / (n * (n - 1)) := by
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show k + 1 ≤ n by omega)
      have := (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hkn)).trans
        (mul_sub_le_bound n (k + 1))
      positivity
    rw [val, ih (k + 1) (by omega) (by omega)]
    have hterm : ∀ r ∈ range (k + 1),
        max (pay (extreme n) d (k + 1) r) (2 * bound n (k + 1) / (n * (n - 1))) =
          if r = 0 ∨ r + 1 = k + 1
            then max (((k : ℝ) + 1) / n) (2 * bound n (k + 1) / (n * (n - 1)))
            else 2 * bound n (k + 1) / (n * (n - 1)) := fun r hr ↦ by
      rw [pay_extreme hn d (k + 1) r (by omega) (by omega) (mem_range.mp hr)]
      split_ifs
      · push_cast; rfl
      · exact max_eq_right hB
    rw [sum_congr rfl hterm, sum_extreme hk]
    by_cases h : n ≤ 2 * k
    · -- Late: stop at the best or the worst item so far.
      have hR : (n : ℝ) ≤ 2 * k := by exact_mod_cast h
      have hb : bound n (k + 1) = ((k : ℝ) + 1) * (n - (k + 1)) := by
        rw [bound, ite_eq_left (by omega)]; push_cast; ring
      rw [max_eq_left, hb, bound, ite_eq_left h]
      · field_simp
        ring
      · rw [hb, div_le_div_iff₀ (mul_pos h0 h1) h0]
        have := mul_nonneg (mul_nonneg hk0.le h0.le) (by linarith : (0 : ℝ) ≤ 2 * k + 1 - n)
        linarith
    · -- Early: go on.
      have hb := bound_succ_of_lt (not_le.mp h)
      rw [max_eq_right, hb, bound, ite_eq_right h]
      · field_simp
        ring
      · have h2 : (2 : ℝ) * k + 1 ≤ n := by exact_mod_cast (show 2 * k + 1 ≤ n by omega)
        have h3 := mul_sub_le_bound n (k + 1)
        push_cast at h3
        rw [div_le_div_iff₀ h0 (mul_pos h0 h1)]
        have h4 := mul_le_mul_of_nonneg_left h3 h0.le
        have h5 := mul_nonneg (mul_nonneg hk0.le h0.le) (by linarith : (0 : ℝ) ≤ n - 2 * k - 1)
        linarith

/-- **The optimal value.** -/
theorem val_extreme {n : ℕ} (hn : 2 ≤ n) : val (extreme n) n 0 =
    2 * (((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ))) / (n * (n - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hv : val (extreme n) n 0 = max (pay (extreme n) d 1 0) (val (extreme n) d 1) := by
    conv_lhs => rw [show val (extreme n) n 0 = val (extreme n) (d + 1) 0 by rw [← hd]]
    rw [val]
    simp
  rw [hv, pay_extreme_one hn (by omega), val_extreme_aux hn d 1 le_rfl (by omega),
    bound_succ_of_lt (k := 0) (by omega)]
  refine max_eq_right ?_
  have h3 := mul_sub_le_half n 1
  rw [Nat.cast_one, one_mul] at h3
  rw [div_le_div_iff₀ h0 (mul_pos h0 h1)]
  have := mul_le_mul_of_nonneg_left h3 h0.le
  linarith

/-- It is exactly twice the optimal probability of picking the second best item. -/
theorem val_extreme_eq_two_mul {n : ℕ} (hn : 2 ≤ n) :
    val (extreme n) n 0 = 2 * val (fun r ↦ if r = 1 then 1 else 0) n 0 := by
  rw [val_extreme hn, val_second hn, mul_div_assoc]

/-- **The best-or-worst problem.** The rule `optRule` picks the best or the worst item with
probability `2 ⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`, and no rule that decides from the relative
ranks seen so far does better. -/
theorem best_or_worst_optimal {n : ℕ} (hn : 2 ≤ n) :
    E n (fun σ ↦ reward (extreme n) (optRule (extreme n) n) σ n 0) =
        2 * (((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ))) / (n * (n - 1)) ∧
      ∀ S : Rule, Adapted S → E n (fun σ ↦ reward (extreme n) S σ n 0) ≤
        2 * (((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ))) / (n * (n - 1)) := by
  rw [← val_extreme hn]
  exact rank_optimal (extreme n) n

/-- Reject the first `s` items, then take the first one that is the best or the worst so far. -/
def extremeRule (s : ℕ) : Rule := fun k _ σ ↦ s ≤ k ∧ (relRank σ k = 0 ∨ relRank σ k = k)

lemma adapted_extremeRule (s : ℕ) : Adapted (extremeRule s) := fun k m hm σ ↦ by
  unfold extremeRule
  rw [relRank_res σ (by omega)]

/-- **An explicit optimal rule.** Rejecting the first `⌊n/2⌋` items and then taking the first
one that is the best or the worst so far reaches the optimal win probability. -/
theorem extremeRule_optimal {n : ℕ} (hn : 2 ≤ n) :
    E n (fun σ ↦ reward (extreme n) (extremeRule (n / 2)) σ n 0) = val (extreme n) n 0 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  refine E_reward_eq_val (adapted_extremeRule _) fun k d hd σ ↦ ?_
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr := relRank_le σ k
  constructor
  · -- Stopping is right from the middle on.
    rintro ⟨hs, hx⟩
    rw [val_extreme_aux hn d (k + 1) (by omega) (by omega),
      pay_extreme hn d (k + 1) _ (by omega) (by omega) (by omega),
      ite_eq_left (hx.imp id (congrArg (· + 1))), bound, ite_eq_left (by omega),
      div_le_div_iff₀ (mul_pos h0 h1) h0]
    have h2 : (n : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (show n ≤ 2 * k + 1 by omega)
    have := mul_nonneg (mul_nonneg hk0.le h0.le) (by linarith : (0 : ℝ) ≤ 2 * k + 1 - n)
    push_cast
    linarith
  · intro hno
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- The first item: going on is at least as good.
      rw [show relRank σ 0 = 0 by omega, pay_extreme_one hn (by omega)]
      have hv := val_extreme_aux hn d 1 le_rfl (by omega)
      rw [Nat.zero_add, hv, bound_succ_of_lt (k := 0) (by omega), div_le_div_iff₀ h0
        (mul_pos h0 h1)]
      have h3 := mul_sub_le_half n 1
      rw [Nat.cast_one, one_mul] at h3
      have := mul_le_mul_of_nonneg_left h3 h0.le
      linarith
    · rw [pay_extreme hn d (k + 1) _ (by omega) (by omega) (by omega)]
      split_ifs with hx
      · -- An extreme item before the middle.
        have hk2 : k < n / 2 := by
          by_contra h
          exact hno ⟨not_lt.mp h, hx.imp id Nat.succ.inj⟩
        rw [val_extreme_aux hn d (k + 1) (by omega) (by omega), bound_succ_of_lt (by omega),
          div_le_div_iff₀ h0 (mul_pos h0 h1)]
        have h2 : (2 : ℝ) * k + 1 ≤ n := by exact_mod_cast (show 2 * k + 1 ≤ n by omega)
        have h3 := mul_sub_le_half n (k + 1)
        push_cast at h3 ⊢
        have h4 := mul_le_mul_of_nonneg_left h3 h0.le
        have h5 := mul_nonneg (mul_nonneg hk0.le h0.le) (by linarith : (0 : ℝ) ≤ n - 2 * k - 1)
        linarith
      · exact val_nonneg _ _ _

/-- The optimal win probability tends to `1/2`. -/
theorem tendsto_extreme : Tendsto (fun n : ℕ ↦ val (extreme n) n 0) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_postdoc.const_mul 2
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [(postdoc_optimal hn).1, val_extreme hn]
  exact (mul_div_assoc _ _ _).symm

end Secretary
