/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Ties

/-!
# Picking the k-th best item: an exact criterion for ties

Let `p(k, n)` be the best chance of stopping exactly at the `k`-th best of `n` items. By
`ExactRank.lean`, `p(k + 1, n + 1) ≤ p(k, n)` and `p(k, n + 1) ≤ p(k, n)`. This file says exactly
when these inequalities are strict, for all `1 ≤ k ≤ n`.

Let `stopChance k n j r` be the chance that the `j`-th item is the `k`-th best of all, if it is the
`r`-th best of the first `j` items, and let `goOn k n j` be the best chance of success after
passing the first `j` items. Both are explicit: the first is a quotient of binomial coefficients
(also `0` unless `1 ≤ r ≤ j`), and the second satisfies the backward recursion `goOn_pred`. So
stopping is right if `stopChance` is larger than `goOn`.

* `bestProb_diag_lt_iff`: `p(k + 1, n + 1) < p(k, n)` if and only if, for some `1 ≤ r ≤ j ≤ n`,
  `stopChance k n (j - 1) (r - 1) - goOn k n (j - 1)` and `stopChance k n j r - goOn k n j` have
  strictly opposite signs.
* `bestProb_succ_lt_iff`: `p(k, n + 1) < p(k, n)` if and only if the same holds for some
  `1 ≤ r ≤ j ≤ n` with `stopChance k n (j - 1) r` in place of `stopChance k n (j - 1) (r - 1)`.

**The idea.** Add a worthless new best item at a random place. At stage `j`, an item of relative
rank `r` is really item `j - 1` with rank `r - 1` if the new item has come, and item `j` with rank
`r` if not. The first inequality is strict exactly when knowing which of the two holds would, at
some point, reverse the decision. The reason is that the value of this knowledge (`gap`) satisfies
an exact recursion (`gap_succ`), whose terms are minima of nonnegative numbers (`term_eq_min`).
-/

open Finset

namespace Secretary.ExactRank

/-! ### The terms of the recursion -/

/-- **The exact form of a term.** Stopping and going on are compared with the best decision of
someone who knows whether the new item has come, and the smaller of the two losses counts. -/
theorem term_eq_min (q : ℕ → ℝ) (d k r : ℕ) : term q d k r =
    min (((k : ℝ) + 1) * max (val q d k - shift (pay q d k) r) 0 +
        d * max (val q (d - 1) (k + 1) - pay q (d - 1) (k + 1) r) 0)
      (gap q d (k + 1) + ((k : ℝ) + 1) * max (shift (pay q d k) r - val q d k) 0 +
        d * max (pay q (d - 1) (k + 1) r - val q (d - 1) (k + 1)) 0) := by
  have e : ∀ x y : ℝ, max x y = x + max (y - x) 0 := fun x y ↦ by
    rw [← max_add_add_left, add_sub_cancel, add_zero, max_comm]
  have e' : ∀ x y : ℝ, max x y = y + max (x - y) 0 := fun x y ↦ by rw [max_comm, e]
  rw [term, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 + d), pay_shift, gap_eq,
    ← min_sub_sub_left]
  congr 1
  · rw [e (shift (pay q d k) r), e (pay q (d - 1) (k + 1) r)]; ring
  · rw [e' (shift (pay q d k) r), e' (pay q (d - 1) (k + 1) r)]; ring

/-- Without a gap one step later, a term vanishes unless the place of the new item reverses the
decision. -/
lemma term_eq_zero {q : ℕ → ℝ} {d k r : ℕ} (hg : gap q d (k + 1) = 0)
    (h : 0 ≤ (shift (pay q d k) r - val q d k) *
      (pay q (d - 1) (k + 1) r - val q (d - 1) (k + 1))) : term q d k r = 0 := by
  have h0 := term_nonneg hg.ge r
  refine le_antisymm ?_ h0
  rw [term_eq_min, hg]
  rcases mul_nonneg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine (min_le_left _ _).trans (le_of_eq ?_)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  · refine (min_le_right _ _).trans (le_of_eq ?_)
    rw [max_eq_right h1, max_eq_right h2]; ring

/-- At the last item there is nothing to know. -/
lemma term_last (q : ℕ → ℝ) (k r : ℕ) : term q 0 k r = 0 := by
  have h := term_eq_min q 0 k r
  have hg : gap q 0 (k + 1) = 0 := by simp [gap, val]
  rw [hg] at h
  rw [h]
  rcases le_total (shift (pay q 0 k) r) (val q 0 k) with h1 | h1
  · rw [max_eq_left (sub_nonneg.mpr h1), max_eq_right (sub_nonpos.mpr h1)]
    simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (sub_nonneg.mpr h1)
  · rw [max_eq_right (sub_nonpos.mpr h1), max_eq_left (sub_nonneg.mpr h1)]
    simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) (sub_nonneg.mpr h1)

/-- A reversed decision makes a term positive. -/
lemma term_pos {q : ℕ → ℝ} {d k r : ℕ}
    (h : (shift (pay q (d + 1) k) r - val q (d + 1) k) *
      (pay q d (k + 1) r - val q d (k + 1)) < 0) : 0 < term q (d + 1) k r := by
  have hg := gap_nonneg q (d + 1) (k + 1)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (lt_min (mul_pos hd (by rw [Nat.add_sub_cancel]; linarith))
      (mul_pos hk h1)).trans_le (min_le_term hg r)
  · exact (lt_min (mul_pos hk (by linarith))
      (mul_pos hd (by rw [Nat.add_sub_cancel]; exact h2))).trans_le (min_le_term' hg r)

/-- If the place of the new item never reverses a decision, knowing it is worth nothing. -/
lemma gap_eq_zero (q : ℕ → ℝ) {n : ℕ}
    (h : ∀ d k r, k + 1 + d = n → r < k + 1 →
      0 ≤ (shift (pay q (d + 1) k) r - val q (d + 1) k) *
        (pay q d (k + 1) r - val q d (k + 1))) :
    ∀ d k, k + d = n + 1 → gap q d k = 0 := by
  intro d
  induction d with
  | zero => intro k _; simp [gap, val]
  | succ d ih =>
    intro k hk
    have h1 := gap_succ q d k
    rw [sum_eq_zero fun r hr ↦ ?_] at h1
    · exact (mul_eq_zero.mp h1).resolve_left (by positivity)
    · cases d with
      | zero => exact term_last q k r
      | succ d => exact term_eq_zero (ih (k + 1) (by omega))
          (h d k r (by omega) (mem_range.mp hr))

/-- The value of knowing the place is positive exactly if this can reverse a decision. -/
theorem gap_pos_iff (K N : ℕ) : 0 < gap (only K) (K + N + 2) 0 ↔
    ∃ d k r, k + 1 + d = K + N + 1 ∧ r < k + 1 ∧
      (shift (pay (only K) (d + 1) k) r - val (only K) (d + 1) k) *
        (pay (only K) d (k + 1) r - val (only K) d (k + 1)) < 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h.ne' (gap_eq_zero (only K) (n := K + N + 1) hc _ _ (by omega))
  · rintro ⟨d, k, r, hk, hr, h⟩
    refine gap_pos_zero K N k (d + 1) (by omega) ?_
    have h1 : 0 < ((k : ℝ) + 1) * gap (only K) (d + 1 + 1) k := by
      rw [gap_succ]
      exact (term_pos h).trans_le (single_le_sum (f := term (only K) (d + 1) k)
        (fun i _ ↦ term_nonneg (gap_nonneg _ _ _) i) (mem_range.mpr hr))
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1

/-! ### The explicit quantities -/

/-- The chance that the `j`-th item is the `k`-th best of `n` items, if it is the `r`-th best of
the first `j`. It is `0` unless `1 ≤ r ≤ j`. -/
noncomputable def stopChance (k n j r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ j then
    ((k - 1).choose (r - 1) : ℝ) * ((n - k).choose (j - r) : ℝ) / (n.choose j : ℝ)
  else 0

/-- The best chance of stopping at the `k`-th best of `n` items if the first `j` are passed. -/
noncomputable def goOn (k n j : ℕ) : ℝ := val (only (k - 1)) (n - j) j

lemma goOn_zero (k n : ℕ) : goOn k n 0 = bestProb k n := rfl

lemma goOn_last (k n : ℕ) : goOn k n n = 0 := by simp [goOn, val]

lemma stopChance_succ {K N d m r : ℕ} (h : m + d = K + N + 1) (hr : r < m) :
    stopChance (K + 1) (K + N + 1) m (r + 1) = pay (only K) d m r := by
  obtain ⟨s, rfl⟩ : ∃ s, m = r + s + 1 := ⟨m - r - 1, by omega⟩
  have h1 := pay_closed K N d r s h
  have h2 : (((K + N + 1).choose (r + s + 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [stopChance, ite_eq_left ⟨by omega, by omega⟩, div_eq_iff h2, h1,
    show K + 1 - 1 = K by omega, show r + 1 - 1 = r by omega,
    show K + N + 1 - (K + 1) = N by omega, show r + s + 1 - (r + 1) = s by omega]

lemma stopChance_shift {K N d m r : ℕ} (h : m + d = K + N + 1) (hr : r ≤ m) :
    stopChance (K + 1) (K + N + 1) m r = shift (pay (only K) d m) r := by
  cases r with
  | zero => simp [stopChance, shift]
  | succ r => exact stopChance_succ h (by omega)

/-- **Backward recursion:** at item `j` one takes the better of stopping and going on. With
`goOn_last` this determines `goOn`. -/
theorem goOn_pred {k n j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    goOn k n (j - 1) = (∑ r ∈ Icc 1 j, max (stopChance k n j r) (goOn k n j)) / j := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, i + 1 + d = K + N + 1 := ⟨K + N + 1 - (i + 1), by omega⟩
  rw [goOn, goOn, Nat.add_sub_cancel, Nat.add_sub_cancel, show K + N + 1 - i = d + 1 by omega,
    show K + N + 1 - (i + 1) = d by omega, val, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  push_cast
  congr 1
  refine sum_congr rfl fun r hr ↦ ?_
  rw [add_comm 1 r, stopChance_succ hd (mem_range.mp hr)]

/-! ### The criteria -/

/-- **When the second inequality is strict:** `p(k + 1, n + 1) < p(k, n)` if and only if, at some
stage, knowing whether a new best item has come would reverse the decision. -/
theorem bestProb_diag_lt_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bestProb (k + 1) (n + 1) < bestProb k n ↔ ∃ j r, 1 ≤ r ∧ r ≤ j ∧ j ≤ n ∧
      (stopChance k n (j - 1) (r - 1) - goOn k n (j - 1)) *
        (stopChance k n j r - goOn k n j) < 0 := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  have key : ∀ d i r, i + 1 + d = K + N + 1 → r < i + 1 →
      (stopChance (K + 1) (K + N + 1) i r - goOn (K + 1) (K + N + 1) i) *
        (stopChance (K + 1) (K + N + 1) (i + 1) (r + 1) - goOn (K + 1) (K + N + 1) (i + 1)) =
      (shift (pay (only K) (d + 1) i) r - val (only K) (d + 1) i) *
        (pay (only K) d (i + 1) r - val (only K) d (i + 1)) := by
    intro d i r h hr
    rw [stopChance_shift (d := d + 1) (by omega) (by omega), stopChance_succ h hr, goOn, goOn,
      show K + N + 1 - i = d + 1 by omega, show K + N + 1 - (i + 1) = d by omega,
      Nat.add_sub_cancel]
  have h0 : bestProb (K + 1 + 1) (K + N + 1 + 1) < bestProb (K + 1) (K + N + 1) ↔
      0 < gap (only K) (K + N + 2) 0 := by
    rw [gap_start, shift_only, mul_pos_iff_of_pos_left (by positivity), sub_pos]
    rfl
  rw [h0, gap_pos_iff]
  constructor
  · rintro ⟨d, i, r, h, hr, hlt⟩
    exact ⟨i + 1, r + 1, by omega, by omega, by omega, by rwa [← key d i r h hr] at hlt⟩
  · rintro ⟨j, r, hr, hrj, hj, hlt⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    refine ⟨K + N + 1 - (i + 1), i, s, by omega, by omega, ?_⟩
    rwa [← key _ i s (by omega) (by omega)]

/-- Turning the ranking upside down, for the chance of success when stopping. -/
lemma stopChance_symm {k n j r : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hr : r ≤ j + 1) :
    stopChance (n + 1 - k) n j r = stopChance k n j (j + 1 - r) := by
  unfold stopChance
  by_cases h : 1 ≤ r ∧ r ≤ j
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩, show n + 1 - k - 1 = n - k by omega,
      show n - (n + 1 - k) = k - 1 by omega, show j + 1 - r - 1 = j - r by omega,
      show j - (j + 1 - r) = r - 1 by omega, mul_comm ((n - k).choose (r - 1) : ℝ)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- Turning the ranking upside down, for the chance of success when going on. -/
lemma goOn_symm {k n j : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hj : j ≤ n) :
    goOn (n + 1 - k) n j = goOn k n j := by
  rw [goOn, goOn, ← val_reverse_aux (only (k - 1)) (n := n) (n - j) j (by omega)]
  refine val_congr (n := n) (fun r hr ↦ ?_) _ _ (by omega)
  simp only [only]
  by_cases h : r = n + 1 - k - 1
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **When the first inequality is strict:** `p(k, n + 1) < p(k, n)` if and only if, at some
stage, knowing whether a new worst item has come would reverse the decision. -/
theorem bestProb_succ_lt_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bestProb k (n + 1) < bestProb k n ↔ ∃ j r, 1 ≤ r ∧ r ≤ j ∧ j ≤ n ∧
      (stopChance k n (j - 1) r - goOn k n (j - 1)) *
        (stopChance k n j r - goOn k n j) < 0 := by
  have key : ∀ j r, 1 ≤ r → r ≤ j → j ≤ n →
      (stopChance (n + 1 - k) n (j - 1) (r - 1) - goOn (n + 1 - k) n (j - 1)) *
        (stopChance (n + 1 - k) n j r - goOn (n + 1 - k) n j) =
      (stopChance k n (j - 1) (j + 1 - r) - goOn k n (j - 1)) *
        (stopChance k n j (j + 1 - r) - goOn k n j) := by
    intro j r h1 h2 h3
    rw [stopChance_symm hk hkn (by omega), stopChance_symm hk hkn (by omega),
      goOn_symm hk hkn (by omega), goOn_symm hk hkn h3,
      show j - 1 + 1 - (r - 1) = j + 1 - r by omega]
  rw [bestProb_symm hk hkn, bestProb_symm (k := k) (n := n + 1) hk (by omega),
    show n + 1 + 1 - k = n + 1 - k + 1 by omega, bestProb_diag_lt_iff (by omega) (by omega)]
  constructor
  · rintro ⟨j, r, h1, h2, h3, h⟩
    exact ⟨j, j + 1 - r, by omega, by omega, h3, by rwa [key j r h1 h2 h3] at h⟩
  · rintro ⟨j, r, h1, h2, h3, h⟩
    refine ⟨j, j + 1 - r, by omega, by omega, h3, ?_⟩
    rwa [key j _ (by omega) (by omega) h3, show j + 1 - (j + 1 - r) = r by omega]

end Secretary.ExactRank
