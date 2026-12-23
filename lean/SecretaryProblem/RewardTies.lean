/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.TieCriterion

/-!
# Any reward for the final rank: when does one more item hurt?

Stopping at the `k`-th best of `n` items earns `g k`, for any real numbers `g 1, g 2, …`, and never
stopping earns `0`. Let `bestReward g n` be the best expected reward over all rules that only see
relative ranks (`bestReward_isGreatest`). Picking one item out of a set `T` of ranks is the case
`g = 1` on `T` and `g = 0` elsewhere (`bestProbIn`, `bestProbIn_isGreatest`); for `T = {1, …, s}`
this is the problem of Gusein-Zade.

Suppose that the last of `n + 1` items is worth nothing, `g (n + 1) = 0`.

* `bestReward_succ_le`: `bestReward g (n + 1) ≤ bestReward g n`.
* `bestReward_succ_lt_iff`: this is strict if and only if, for some `1 ≤ r ≤ j ≤ n`,
  `stopReward g n (j - 1) r - goOnReward g n (j - 1)` and `stopReward g n j r - goOnReward g n j`
  have strictly opposite signs.
* `bestProbIn_succ_lt_iff`: the same for picking an item whose rank lies in `T`.

Here `stopReward g n j r` is the expected reward for stopping at the `j`-th item if it is the `r`-th
best so far, and `goOnReward g n j` is the best expected reward after passing the first `j` items.
The first is an explicit sum, the second satisfies the backward recursion `goOnReward_pred`.

`TieCriterion.lean` proves this for a single rank, where the reward must be `only K`. The recursion
for `gap` there holds for every reward. What is new is that a positive gap at one stage always gives
a positive gap at the stage before (`gap_pos_back`): the payoffs for stopping have an average of at
most the value of going on, so there is always a relative rank at which going on is right
(`exists_pay_le`).
-/

open Finset Equiv

namespace Secretary.ExactRank

/-! ### The value of knowing the place of the new item, for any reward -/

/-- Unless this is the last item, there is a relative rank at which it is right to go on. -/
lemma exists_pay_le (q : ℕ → ℝ) (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ r ∈ range m, pay q (d + 1) m r ≤ val q (d + 1) m := by
  by_contra hc
  push Not at hc
  have h1 := sum_pay_succ q (fun _ ↦ 1) d m
  have h2 := sum_lt_sum_of_nonempty (s := range m) ⟨0, mem_range.mpr hm⟩ hc
  have h3 := val_succ_mul q d m
  have h4 : ∑ r ∈ range (m + 1), pay q d (m + 1) r ≤
      ∑ r ∈ range (m + 1), max (pay q d (m + 1) r) (val q d (m + 1)) :=
    sum_le_sum fun r _ ↦ le_max_left _ _
  simp only [one_mul, mul_one, add_sub_cancel] at h1
  rw [← mul_sum] at h1
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  rw [← h3] at h4
  have h5 := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  have h6 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  rw [h1] at h5
  linarith

/-- A positive gap gives a positive gap one step earlier. -/
lemma gap_pos_back (q : ℕ → ℝ) {d k : ℕ} (hg : 0 < gap q (d + 1) (k + 1)) :
    0 < gap q (d + 1 + 1) k := by
  obtain ⟨r, hr, hle⟩ := exists_pay_le (shift q) d (m := k + 1) k.succ_pos
  have h1 : 0 < ((k : ℝ) + 1) * gap q (d + 1 + 1) k := by
    rw [gap_succ]
    exact hg.trans_le ((gap_le_term hle).trans
      (single_le_sum (f := term q (d + 1) k) (fun i _ ↦ term_nonneg hg.le i) hr))
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h1

lemma gap_pos_start (q : ℕ → ℝ) {n : ℕ} : ∀ k d, k + (d + 1) = n + 1 →
    0 < gap q (d + 1) k → 0 < gap q (n + 1) 0 := by
  intro k
  induction k with
  | zero => intro d h hg; rwa [show n + 1 = d + 1 by omega]
  | succ k ih => intro d h hg; exact ih (d + 1) (by omega) (gap_pos_back q hg)

/-- **For any reward, the value of knowing the place is positive exactly if this can reverse a
decision.** -/
theorem gap_pos_iff_reversal (q : ℕ → ℝ) (n : ℕ) : 0 < gap q (n + 1) 0 ↔
    ∃ d k r, k + 1 + d = n ∧ r < k + 1 ∧
      (shift (pay q (d + 1) k) r - val q (d + 1) k) *
        (pay q d (k + 1) r - val q d (k + 1)) < 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h.ne' (gap_eq_zero q (n := n) hc _ _ (by omega))
  · rintro ⟨d, k, r, hk, hr, h⟩
    refine gap_pos_start q k (d + 1) (by omega) ?_
    have h1 : 0 < ((k : ℝ) + 1) * gap q (d + 1 + 1) k := by
      rw [gap_succ]
      exact (term_pos h).trans_le (single_le_sum (f := term q (d + 1) k)
        (fun i _ ↦ term_nonneg (gap_nonneg _ _ _) i) (mem_range.mpr hr))
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1

/-! ### The explicit quantities -/

/-- The best expected reward with `n` items, if stopping at the `k`-th best one earns `g k` and
never stopping earns `0`. See `bestReward_isGreatest`. -/
noncomputable def bestReward (g : ℕ → ℝ) (n : ℕ) : ℝ := val (fun r ↦ g (r + 1)) n 0

/-- `bestReward g n` is the largest expected reward over all rules that decide from the relative
ranks seen so far, and some rule reaches it. -/
theorem bestReward_isGreatest (g : ℕ → ℝ) (n : ℕ) :
    IsGreatest {x | ∃ S : Rule, Adapted S ∧
      x = E n (fun σ ↦ reward (fun r ↦ g (r + 1)) S σ n 0)} (bestReward g n) := by
  obtain ⟨h1, h2⟩ := rank_optimal (fun r ↦ g (r + 1)) n
  exact ⟨⟨optRule _ n, adapted_optRule _ n, h1.symm⟩, by rintro x ⟨S, hS, rfl⟩; exact h2 S hS⟩

/-- The expected reward for stopping at the `j`-th of `n` items, if it is the `r`-th best of the
first `j`. It is `0` unless `1 ≤ r ≤ j`. -/
noncomputable def stopReward (g : ℕ → ℝ) (n j r : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, g k * stopChance k n j r

/-- The best expected reward with `n` items if the first `j` are passed. -/
noncomputable def goOnReward (g : ℕ → ℝ) (n j : ℕ) : ℝ := val (fun r ↦ g (r + 1)) (n - j) j

lemma goOnReward_zero (g : ℕ → ℝ) (n : ℕ) : goOnReward g n 0 = bestReward g n := rfl

lemma goOnReward_last (g : ℕ → ℝ) (n : ℕ) : goOnReward g n n = 0 := by simp [goOnReward, val]

/-- The expected reward is the sum over the possible final ranks. -/
lemma pay_eq_sum (q : ℕ → ℝ) {n : ℕ} : ∀ d m r, m + d = n → r < m →
    pay q d m r = ∑ K ∈ range n, q K * pay (only K) d m r := by
  intro d
  induction d with
  | zero =>
    rintro m r rfl hr
    simp only [pay, only, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
  | succ d ih =>
    intro m r hm hr
    rw [pay_succ, ih (m + 1) (r + 1) (by omega) (by omega), ih (m + 1) r (by omega) (by omega),
      mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun K _ ↦ by rw [pay_succ]; ring

lemma stopReward_succ (g : ℕ → ℝ) {n d m r : ℕ} (h : m + d = n) (hr : r < m) :
    stopReward g n m (r + 1) = pay (fun r ↦ g (r + 1)) d m r := by
  rw [pay_eq_sum _ d m r h hr, stopReward, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  refine sum_congr rfl fun K hK ↦ ?_
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by have := mem_range.mp hK; omega⟩
  rw [add_comm 1 K, stopChance_succ h hr]

lemma stopReward_eq_zero (g : ℕ → ℝ) {n j r : ℕ} (h : ¬ (1 ≤ r ∧ r ≤ j)) :
    stopReward g n j r = 0 :=
  sum_eq_zero fun k _ ↦ by rw [stopChance, ite_eq_right h, mul_zero]

/-- **Backward recursion:** at item `j` one takes the better of stopping and going on. With
`goOnReward_last` this determines `goOnReward`. -/
theorem goOnReward_pred (g : ℕ → ℝ) {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    goOnReward g n (j - 1) = (∑ r ∈ Icc 1 j, max (stopReward g n j r) (goOnReward g n j)) / j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = n := ⟨n - (i + 1), by omega⟩
  rw [goOnReward, goOnReward, Nat.add_sub_cancel, show n - i = d + 1 by omega,
    show n - (i + 1) = d by omega, val, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  push_cast
  congr 1
  refine sum_congr rfl fun r hr ↦ ?_
  rw [add_comm 1 r, stopReward_succ g hd (mem_range.mp hr)]

/-! ### Adding a worst item that is worth nothing -/

/-- The reward with the ranking of `n` items turned upside down, counting ranks from `0`. -/
def flipped (g : ℕ → ℝ) (n : ℕ) : ℕ → ℝ := fun r ↦ g (n - 1 - r + 1)

lemma val_flipped (g : ℕ → ℝ) {n d k : ℕ} (h : k + d = n) :
    val (flipped g n) d k = val (fun r ↦ g (r + 1)) d k :=
  val_reverse_aux (fun r ↦ g (r + 1)) d k h

lemma pay_flipped (g : ℕ → ℝ) {n d m r : ℕ} (h : m + d = n) (hr : r < m) :
    pay (flipped g n) d m r = stopReward g n m (m - r) := by
  have h1 : pay (flipped g n) d m r = pay (fun r ↦ g (r + 1)) d m (m - 1 - r) :=
    pay_reverse (fun r ↦ g (r + 1)) d m r h hr
  rw [h1, show m - r = m - 1 - r + 1 by omega, stopReward_succ g h (by omega)]

/-- With the ranking turned upside down, a new worst item is a new best item. -/
lemma bestReward_succ_eq {g : ℕ → ℝ} {n : ℕ} (h : g (n + 1) = 0) :
    bestReward g (n + 1) = val (shift (flipped g n)) (n + 1) 0 := by
  rw [bestReward, ← val_flipped g (n := n + 1) (by omega)]
  refine val_congr (n := n + 1) (fun r hr ↦ ?_) _ _ (by omega)
  cases r with
  | zero =>
    change g (n + 1 - 1 - 0 + 1) = 0
    rw [show n + 1 - 1 - 0 + 1 = n + 1 by omega, h]
  | succ r =>
    change g (n + 1 - 1 - (r + 1) + 1) = g (n - 1 - r + 1)
    rw [show n + 1 - 1 - (r + 1) + 1 = n - 1 - r + 1 by omega]

lemma gap_flipped {g : ℕ → ℝ} {n : ℕ} (h : g (n + 1) = 0) :
    gap (flipped g n) (n + 1) 0 = ((n : ℝ) + 1) * (bestReward g n - bestReward g (n + 1)) := by
  rw [gap_start, val_flipped g (by omega), ← bestReward_succ_eq h]
  rfl

/-- **One more item never helps** if the worst of `n + 1` items is worth nothing. -/
theorem bestReward_succ_le {g : ℕ → ℝ} {n : ℕ} (h : g (n + 1) = 0) :
    bestReward g (n + 1) ≤ bestReward g n := by
  have h1 := gap_nonneg (flipped g n) (n + 1) 0
  rw [gap_flipped h] at h1
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h1)

/-- **When one more item strictly hurts**, for any reward `g` with `g (n + 1) = 0`: if and only if,
at some stage, knowing whether the worst of `n + 1` items has come would reverse the decision. -/
theorem bestReward_succ_lt_iff {g : ℕ → ℝ} {n : ℕ} (h : g (n + 1) = 0) :
    bestReward g (n + 1) < bestReward g n ↔ ∃ j r, 1 ≤ r ∧ r ≤ j ∧ j ≤ n ∧
      (stopReward g n (j - 1) r - goOnReward g n (j - 1)) *
        (stopReward g n j r - goOnReward g n j) < 0 := by
  have h0 : bestReward g (n + 1) < bestReward g n ↔ 0 < gap (flipped g n) (n + 1) 0 := by
    rw [gap_flipped h, mul_pos_iff_of_pos_left (by positivity), sub_pos]
  have key : ∀ d i r, i + 1 + d = n → r < i + 1 →
      (shift (pay (flipped g n) (d + 1) i) r - val (flipped g n) (d + 1) i) *
        (pay (flipped g n) d (i + 1) r - val (flipped g n) d (i + 1)) =
      (stopReward g n i (i + 1 - r) - goOnReward g n i) *
        (stopReward g n (i + 1) (i + 1 - r) - goOnReward g n (i + 1)) := by
    intro d i r hd hr
    have e1 : shift (pay (flipped g n) (d + 1) i) r = stopReward g n i (i + 1 - r) := by
      cases r with
      | zero => exact (stopReward_eq_zero g (by omega)).symm
      | succ r =>
        change pay (flipped g n) (d + 1) i r = _
        rw [pay_flipped g (by omega) (by omega), show i + 1 - (r + 1) = i - r by omega]
    rw [e1, pay_flipped g hd hr, val_flipped g (by omega), val_flipped g hd, goOnReward,
      goOnReward, show n - i = d + 1 by omega, show n - (i + 1) = d by omega]
  rw [h0, gap_pos_iff_reversal]
  constructor
  · rintro ⟨d, i, r, hd, hr, hlt⟩
    refine ⟨i + 1, i + 1 - r, by omega, by omega, by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    rwa [key d i r hd hr] at hlt
  · rintro ⟨j, r, hr, hrj, hj, hlt⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ⟨n - (i + 1), i, i + 1 - r, by omega, by omega, ?_⟩
    rw [key _ i _ (by omega) (by omega), show i + 1 - (i + 1 - r) = r by omega]
    rwa [Nat.add_sub_cancel] at hlt

/-! ### Picking an item from a set of ranks -/

/-- Started at position `k`, the rule first stops at an item whose rank lies in `T`, where rank `1`
is the best. -/
def PicksInFrom (T : Finset ℕ) (S : Rule) (k : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ j, k ≤ j ∧ (∃ h : j < n, (σ ⟨j, h⟩ : ℕ) + 1 ∈ T) ∧ S j n σ ∧ ∀ i, k ≤ i → i < j → ¬ S i n σ

/-- Reward `1` for the ranks in `T`, else `0`. -/
noncomputable def inSet (T : Finset ℕ) : ℕ → ℝ := fun k ↦ if k ∈ T then 1 else 0

/-- The best chance of stopping at an item whose rank among all `n` items lies in `T`. See
`bestProbIn_isGreatest`. -/
noncomputable def bestProbIn (T : Finset ℕ) (n : ℕ) : ℝ := bestReward (inSet T) n

open Classical in
/-- With this reward one earns the indicator of stopping at an item whose rank lies in `T`. -/
lemma reward_inSet (T : Finset ℕ) (S : Rule) {n : ℕ} (σ : Perm (Fin n)) :
    ∀ d k, k + d = n → reward (fun r ↦ inSet T (r + 1)) S σ d k =
      if PicksInFrom T S k σ then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [reward, ite_eq_right]
    rintro ⟨j, hj, ⟨h, -⟩, -⟩
    omega
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    have hrk : rk σ k = σ ⟨k, hkn⟩ := by unfold rk; rw [dite_eq_left hkn]
    rw [reward]
    by_cases hs : S k n σ
    · rw [ite_eq_left hs, hrk, inSet]
      refine if_congr ⟨fun hr ↦ ⟨k, le_rfl, ⟨hkn, hr⟩, hs, fun i hi hik ↦ by omega⟩, ?_⟩ rfl rfl
      rintro ⟨j, hj, ⟨hjn, hr⟩, -, hfirst⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hr
      · exact absurd hs (hfirst k le_rfl hlt)
    · rw [ite_eq_right hs, ih (k + 1) (by omega)]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨j, hj, hr, hsj, hfirst⟩
        refine ⟨j, by omega, hr, hsj, fun i hi hij ↦ ?_⟩
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact hs
        · exact hfirst i hlt hij
      · rintro ⟨j, hj, hr, hsj, hfirst⟩
        have : k ≠ j := fun e ↦ hs (e ▸ hsj)
        exact ⟨j, by omega, hr, hsj, fun i hi hij ↦ hfirst i (by omega) hij⟩

lemma E_reward_inSet (T : Finset ℕ) (S : Rule) (n : ℕ) :
    E n (fun σ ↦ reward (fun r ↦ inSet T (r + 1)) S σ n 0) =
      prob n (fun σ ↦ PicksInFrom T S 0 σ) := by
  classical
  rw [← E_ite]
  exact E_congr fun σ ↦ reward_inSet T S σ n 0 (Nat.zero_add n)

/-- `bestProbIn T n` is the largest chance over all rules that decide from the relative ranks seen
so far, and some rule reaches it. -/
theorem bestProbIn_isGreatest (T : Finset ℕ) (n : ℕ) :
    IsGreatest {x | ∃ S : Rule, Adapted S ∧ x = prob n (fun σ ↦ PicksInFrom T S 0 σ)}
      (bestProbIn T n) := by
  have h := bestReward_isGreatest (inSet T) n
  simp only [E_reward_inSet] at h
  exact h

/-- For a single rank this is `bestProb`. -/
theorem bestProbIn_singleton {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : bestProbIn {k} n = bestProb k n := by
  refine val_congr (n := n) (fun r _ ↦ ?_) _ _ (by omega)
  simp only [inSet, only, mem_singleton]
  by_cases h : r = k - 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- One more item never makes it easier to pick an item from a set of ranks. -/
theorem bestProbIn_succ_le {T : Finset ℕ} {n : ℕ} (hT : ∀ k ∈ T, k ≤ n) :
    bestProbIn T (n + 1) ≤ bestProbIn T n :=
  bestReward_succ_le (ite_eq_right fun h ↦ by have := hT _ h; omega)

/-- **When one more item makes it strictly harder to pick an item from a set of ranks.** -/
theorem bestProbIn_succ_lt_iff {T : Finset ℕ} {n : ℕ} (hT : ∀ k ∈ T, k ≤ n) :
    bestProbIn T (n + 1) < bestProbIn T n ↔ ∃ j r, 1 ≤ r ∧ r ≤ j ∧ j ≤ n ∧
      (stopReward (inSet T) n (j - 1) r - goOnReward (inSet T) n (j - 1)) *
        (stopReward (inSet T) n j r - goOnReward (inSet T) n j) < 0 :=
  bestReward_succ_lt_iff (ite_eq_right fun h ↦ by have := hT _ h; omega)

end Secretary.ExactRank
