/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.ExactRank

/-!
# Picking the item of a given rank: the cube-root law

`bestProb k n` is the best chance of stopping exactly at the `k`-th best of `n` items, over all
rules that only see relative ranks (`bestProb_isGreatest`). For middle ranks it tends to zero as
`n` grows. The rate is due to Móri (*Hitting a small group of middle ranked candidates in the
secretary problem*, 1988): when `k` and `n - k` both tend to infinity, the chance is asymptotic to
a constant times `(k (n - k) / n) ^ (-1/3)`. This file proves bounds of that order with explicit
constants, for every `n` and every `1 ≤ k ≤ n`.

* `bestProb_cube_root`: with `v = k (n + 1 - k) / (n + 1)`, the chance is at least
  `v ^ (-1/3) / 64` and at most `2 v ^ (-1/3)`.

Let `t` be the cube root of `v`.

**Upper bound.** With `d` places to go, an item is exactly the target with probability at most
`2 √((n + 1)² / (k (n + 1 - k) (d + 1)))` (`pay_only_le`). This probability is a multiple of a
hypergeometric weight, and a large weight would have many neighbours of about the same size
(`wt_chain`), more than the total allows. The target is among the last `d` items with probability
`d / n` (`val_le_div`). For `d ≈ n / t` both are at most `2 / t`.

**Lower bound.** Let all but the last `D ≈ n / (16 t)` items pass. Then stop at the first one whose
relative rank is within `t / 2` of the rank expected for the target. By Chebyshev's inequality the
target passes this test with probability at least `3/4` (`window_mass`), and other items rarely do,
so this wins at least half of the times that the target is among the last `D` items (`val_ge`).
-/

open Finset

namespace Secretary.ExactRank

/-! ### The first two moments of the relative rank of the target -/

lemma pay_only_nonneg (K d : ℕ) {m r : ℕ} (hr : r ≤ m) : 0 ≤ pay (only K) d m r :=
  (pay_mem (only_nonneg K) (only_le_one K) d m r hr).1

/-- First moment: the relative rank is centred at `(m - 1) * K / (K + N)`. Here `m = k + 1`. -/
lemma sum_pay_first (K N : ℕ) : ∀ d k, k + 1 + d = K + N + 1 →
    ∑ r ∈ range (k + 1), ((r : ℝ) - k * (K / (K + N))) * pay (only K) d (k + 1) r = 0 := by
  intro d
  induction d with
  | zero =>
    intro k h
    obtain rfl : k = K + N := by omega
    simp only [pay, only, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
    push_cast
    rcases eq_or_ne ((K : ℝ) + N) 0 with h0 | h0
    · have : (K : ℝ) = 0 := by
        have h1 : (0 : ℝ) ≤ K := by positivity
        have h2 : (0 : ℝ) ≤ N := by positivity
        linarith
      rw [this]; simp
    · field_simp; ring
  | succ d ih =>
    intro k h
    have h1 := sum_pay_succ (only K) (fun r ↦ (r : ℝ) - k * (K / (K + N))) d (k + 1)
    have h2 := ih (k + 1) (by omega)
    have hm : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hm
    rw [h1, zero_mul]
    calc _ = (k : ℝ) * ∑ r ∈ range (k + 1 + 1),
          ((r : ℝ) - (k + 1 : ℕ) * (K / (K + N))) * pay (only K) d (k + 1 + 1) r := by
          rw [mul_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          rcases r with _ | r
          · push_cast; ring
          · push_cast [Nat.add_sub_cancel]; ring
      _ = 0 := by rw [h2, mul_zero]

/-- Second moment, normalized by the mass `m / n`: at most `d γ (1 - γ)`. -/
lemma sum_pay_second (K N : ℕ) : ∀ d k, k + 1 + d = K + N + 1 →
    ∑ r ∈ range (k + 1), ((r : ℝ) - k * (K / (K + N))) ^ 2 * pay (only K) d (k + 1) r ≤
      (k + 1) / (K + N + 1) * (d * ((K / (K + N)) * (1 - K / (K + N)))) := by
  intro d
  induction d with
  | zero =>
    intro k h
    obtain rfl : k = K + N := by omega
    simp only [pay, only, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
    push_cast
    rcases eq_or_ne ((K : ℝ) + N) 0 with h0 | h0
    · have : (K : ℝ) = 0 := by
        have h1 : (0 : ℝ) ≤ K := by positivity
        have h2 : (0 : ℝ) ≤ N := by positivity
        linarith
      rw [this]; simp
    · rw [show (K : ℝ) - (K + N) * (K / (K + N)) = 0 by field_simp; ring]; simp
  | succ d ih =>
    intro k h
    set γ : ℝ := K / (K + N) with hγ
    have h1 := sum_pay_succ (only K) (fun r ↦ ((r : ℝ) - k * γ) ^ 2) d (k + 1)
    have h2 := ih (k + 1) (by omega)
    have h3 := sum_pay_first K N d (k + 1) (by omega)
    have h4 := sum_pay K N d (k + 1 + 1) (by omega)
    rw [← hγ] at h3
    have hγ0 : 0 ≤ γ := by positivity
    have hγ1 : γ ≤ 1 := by
      rw [hγ]; exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
        (by positivity)
    set A : ℝ := ∑ r ∈ range (k + 1 + 1),
      ((r : ℝ) - (k + 1 : ℕ) * γ) ^ 2 * pay (only K) d (k + 1 + 1) r with hA
    have hA0 : 0 ≤ A := sum_nonneg fun r hr ↦ by
      exact mul_nonneg (sq_nonneg _) (pay_only_nonneg K d (mem_range.mp hr).le)
    have key : (∑ r ∈ range (k + 1), ((r : ℝ) - k * γ) ^ 2 * pay (only K) (d + 1) (k + 1) r) *
        ((k + 1 : ℕ) + 1) = ((k : ℝ) - 1) * A + (1 - 2 * γ) * 0 +
          (k + 1) * (γ * (1 - γ)) * (((k + 1 + 1 : ℕ) : ℝ) / (K + N + 1)) := by
      rw [h1, ← h3, ← h4, hA, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun r _ ↦ ?_
      rcases r with _ | r
      · push_cast; ring
      · push_cast [Nat.add_sub_cancel]; ring
    have hm : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_right ?_ hm
    rw [key]
    have hn : (0 : ℝ) < K + N + 1 := by positivity
    have hg : 0 ≤ γ * (1 - γ) := mul_nonneg hγ0 (by linarith)
    push_cast at h2 ⊢
    have h5 : ((k : ℝ) - 1) * A ≤ (k + 1) * ((k + 1 + 1) / (K + N + 1) * (d * (γ * (1 - γ)))) := by
      calc ((k : ℝ) - 1) * A ≤ (k + 1) * A := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ (k + 1) * ((k + 1 + 1) / (K + N + 1) * (d * (γ * (1 - γ)))) +
          (k + 1) * (γ * (1 - γ)) * ((k + 1 + 1) / (K + N + 1)) := by linarith
      _ = _ := by ring

/-! ### No single final rank is likely -/

/-- Unnormalized hypergeometric weights. -/
noncomputable def wt (K N M a : ℕ) : ℝ :=
  if a ≤ M then ((K.choose a : ℕ) : ℝ) * ((N.choose (M - a) : ℕ) : ℝ) else 0

lemma wt_nonneg (K N M a : ℕ) : 0 ≤ wt K N M a := by unfold wt; split_ifs <;> positivity

lemma wt_sum (K N M : ℕ) : ∑ a ∈ range (M + 1), wt K N M a = ((K + N).choose M : ℕ) := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ K.choose a * N.choose b)]
  push_cast
  refine sum_congr rfl fun a ha ↦ ?_
  rw [wt, ite_eq_left (by have := mem_range.mp ha; omega)]

/-- The ratio of two neighbouring weights, without division. -/
lemma wt_step (K N M a : ℕ) (ha : a ≤ M) :
    wt K N M (a + 1) * (((a : ℝ) + 1) * ((N : ℝ) - M + (a + 1))) =
      wt K N M a * (((K : ℝ) - a) * ((M : ℝ) - a)) := by
  rcases eq_or_lt_of_le ha with rfl | h
  · rw [wt, ite_eq_right (by omega)]; ring
  · rw [wt, wt, ite_eq_left (by omega), ite_eq_left ha]
    have c1 := choose_step K a
    have c2 := choose_step N (M - (a + 1))
    rw [show M - (a + 1) + 1 = M - a by omega, Nat.cast_sub (show a + 1 ≤ M by omega)] at c2
    push_cast at c2
    linear_combination ((N.choose (M - (a + 1)) : ℕ) : ℝ) * ((N : ℝ) - M + (a + 1)) * c1 -
      ((K.choose a : ℕ) : ℝ) * ((K : ℝ) - a) * c2

/-- The inverse of the variance scale. -/
noncomputable def sg (K N M : ℕ) : ℝ :=
  ((K : ℝ) + N + 2) ^ 3 / ((K + 1) * (N + 1) * (M + 1) * ((K : ℝ) + N + 1 - M))

lemma sg_pos {K N M : ℕ} (hM : M ≤ K + N) : 0 < sg K N M := by
  have : (M : ℝ) ≤ K + N := by exact_mod_cast hM
  have h : (0 : ℝ) < (K : ℝ) + N + 1 - M := by linarith
  unfold sg; positivity

/-- Right of the mean, the weights decrease slowly. -/
lemma wt_ratio {K N M a : ℕ} (hM : M ≤ K + N) {l : ℝ} (hl : 0 ≤ l)
    (h : ((a : ℝ) + 1) * (K + N + 2) ≤ (K + 1) * (M + 1) + l * (K + N + 2)) :
    (1 - l * sg K N M) * wt K N M a ≤ wt K N M (a + 1) := by
  have hs := sg_pos hM
  have hMr : (M : ℝ) ≤ K + N := by exact_mod_cast hM
  rcases lt_or_ge M a with haM | haM
  · rw [wt, wt, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  by_cases h0 : wt K N M a = 0
  · rw [h0, mul_zero]; exact wt_nonneg _ _ _ _
  have hN : M - a ≤ N := by
    by_contra hc
    exact h0 (by rw [wt, ite_eq_left haM, Nat.choose_eq_zero_of_lt (not_le.mp hc)]; simp)
  have hN' : (M : ℝ) ≤ N + a := by exact_mod_cast (show M ≤ N + a by omega)
  set D : ℝ := ((a : ℝ) + 1) * ((N : ℝ) - M + (a + 1)) with hD
  have hDpos : 0 < D := mul_pos (by positivity) (by linarith)
  have key : (1 - l * sg K N M) * D ≤ ((K : ℝ) - a) * ((M : ℝ) - a) := by
    have e1 : ((K : ℝ) - a) * ((M : ℝ) - a) =
        D + ((K + 1) * (M + 1) - ((a : ℝ) + 1) * (K + N + 2)) := by rw [hD]; ring
    rw [e1]
    have hlsD : 0 ≤ l * sg K N M * D := by positivity
    rcases le_or_gt (((a : ℝ) + 1) * (K + N + 2)) ((K + 1) * (M + 1)) with h1 | h1
    · linarith
    · have hT : (0 : ℝ) < K + N + 2 := by positivity
      have hDP : (K + 1) * (N + 1) * (M + 1) * ((K : ℝ) + N + 1 - M) ≤ D * (K + N + 2) ^ 2 := by
        have a1 : ((K : ℝ) + 1) * (M + 1) ≤ ((a : ℝ) + 1) * (K + N + 2) := h1.le
        have a2 : ((N : ℝ) + 1) * (K + N + 1 - M) ≤ ((N : ℝ) - M + (a + 1)) * (K + N + 2) := by
          nlinarith
        have a3 : (0 : ℝ) ≤ ((N : ℝ) + 1) * (K + N + 1 - M) :=
          mul_nonneg (by positivity) (by linarith)
        have := mul_le_mul a1 a2 a3 (by positivity)
        rw [hD]; nlinarith
      have hsD : (K : ℝ) + N + 2 ≤ sg K N M * D := by
        have hq : (0 : ℝ) < (K + 1) * (N + 1) * (M + 1) * ((K : ℝ) + N + 1 - M) :=
          mul_pos (by positivity) (by linarith)
        rw [sg, div_mul_eq_mul_div, le_div_iff₀ hq]
        nlinarith [mul_le_mul_of_nonneg_left hDP hT.le]
      nlinarith [mul_le_mul_of_nonneg_left hsD hl]
  have := wt_step K N M a haM
  rw [← hD] at this
  apply le_of_mul_le_mul_right _ hDpos
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left key (wt_nonneg K N M a)]

/-- Up to the mean, a weight is followed by others of about the same size. -/
lemma wt_chain {K N M r : ℕ} (hM : M ≤ K + N)
    (hr : (r : ℝ) * (K + N + 2) ≤ (K + 1) * (M + 1)) (i : ℕ) :
    (1 - sg K N M * (i * (i + 1) / 2)) * wt K N M r ≤ wt K N M (r + i) := by
  have hs := sg_pos hM
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := wt_ratio (a := r + i) hM (l := (i : ℝ) + 1) (by positivity)
      (by push_cast; nlinarith)
    have h0 := wt_nonneg K N M r
    rw [show r + (i + 1) = r + i + 1 by ring]
    push_cast
    rcases le_or_gt 0 (1 - ((i : ℝ) + 1) * sg K N M) with hp | hp
    · refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_left ih hp)) h1
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : 0 ≤ (((i : ℝ) + 1) * sg K N M) * (sg K N M * (i * (i + 1) / 2)) := by positivity
      nlinarith
    · have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hc : 1 - sg K N M * (((i : ℝ) + 1) * (i + 1 + 1) / 2) ≤ 0 := by
        nlinarith [mul_nonneg (mul_nonneg hs.le hi) hi, mul_nonneg hs.le hi]
      exact (mul_nonpos_of_nonpos_of_nonneg hc h0).trans (wt_nonneg _ _ _ _)

lemma sum_cubic (c : ℝ) (w : ℕ) :
    ∑ i ∈ range (w + 1), (1 - c * ((i : ℝ) * (i + 1) / 2)) =
      (w + 1) - c * (w * (w + 1) * (w + 2) / 6) := by
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `wt_le` for the ranks up to the mean. -/
lemma wt_le_left {K N M r : ℕ} (hM : M ≤ K + N)
    (hr : (r : ℝ) * (K + N + 2) ≤ (K + 1) * (M + 1)) :
    wt K N M r ≤ 2 * √(sg K N M) * ((K + N).choose M : ℕ) := by
  have hs := sg_pos hM
  have hq : 0 < √(sg K N M) := Real.sqrt_pos.mpr hs
  have hqq : √(sg K N M) * √(sg K N M) = sg K N M := Real.mul_self_sqrt hs.le
  have h0 := wt_nonneg K N M r
  set q := √(sg K N M) with hqdef
  set w := ⌊1 / q⌋₊
  have w1 : (w : ℝ) ≤ 1 / q := Nat.floor_le (by positivity)
  have w2 : 1 / q < w + 1 := Nat.lt_floor_add_one _
  have w3 : (w : ℝ) * q ≤ 1 := by rwa [le_div_iff₀ hq] at w1
  have w4 : 1 < ((w : ℝ) + 1) * q := by rwa [div_lt_iff₀ hq] at w2
  -- the window `r, …, r + w` carries at most the total mass
  have hsum : ∑ i ∈ range (w + 1), wt K N M (r + i) ≤ ((K + N).choose M : ℕ) := by
    rw [← wt_sum]
    have e : ∑ i ∈ range (w + 1), wt K N M (r + i) =
        ∑ a ∈ Ico r (r + (w + 1)), wt K N M a := by
      rw [sum_Ico_eq_sum_range]; simp
    rw [e]
    calc _ ≤ ∑ a ∈ range (M + 1 + (r + (w + 1))), wt K N M a :=
          sum_le_sum_of_subset_of_nonneg
            (fun a ha ↦ by have := mem_Ico.mp ha; exact mem_range.mpr (by omega))
            fun a _ _ ↦ wt_nonneg _ _ _ _
      _ = _ := by
          symm
          refine sum_subset (range_subset_range.mpr (by omega)) fun a _ ha ↦ ?_
          rw [wt, ite_eq_right (by have := mt mem_range.mpr ha; omega)]
  have hlow : (((w : ℝ) + 1) - sg K N M * (w * (w + 1) * (w + 2) / 6)) * wt K N M r ≤
      ((K + N).choose M : ℕ) := by
    rw [← sum_cubic, sum_mul]
    exact (sum_le_sum fun i _ ↦ wt_chain hM hr i).trans hsum
  have hhalf : ((w : ℝ) + 1) / 2 ≤ (w + 1) - sg K N M * (w * (w + 1) * (w + 2) / 6) := by
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
    have hs1 : sg K N M * ((w : ℝ) * (w + 2)) ≤ 3 := by
      rcases Nat.eq_zero_or_pos w with h | h
      · rw [h]; norm_num
      · have h1 : (1 : ℝ) ≤ w := by exact_mod_cast h
        have h2 : sg K N M * ((w : ℝ) * w) ≤ 1 := by
          rw [← hqq]
          nlinarith [mul_nonneg hw0 hq.le]
        nlinarith [mul_nonneg hs.le hw0, mul_nonneg hs.le (mul_nonneg hw0 (sub_nonneg.mpr h1))]
    nlinarith
  have hfin : ((w : ℝ) + 1) / 2 * wt K N M r ≤ ((K + N).choose M : ℕ) :=
    (mul_le_mul_of_nonneg_right hhalf h0).trans hlow
  calc wt K N M r ≤ (((w : ℝ) + 1) * q) * wt K N M r := by nlinarith
    _ = 2 * q * (((w : ℝ) + 1) / 2 * wt K N M r) := by ring
    _ ≤ 2 * q * ((K + N).choose M : ℕ) := mul_le_mul_of_nonneg_left hfin (by positivity)

lemma wt_swap {K N M r : ℕ} (hr : r ≤ M) : wt K N M r = wt N K M (M - r) := by
  rw [wt, wt, ite_eq_left hr, ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hr, mul_comm]

lemma sg_swap (K N M : ℕ) : sg K N M = sg N K M := by
  unfold sg
  rw [show (K : ℝ) + N + 2 = N + K + 2 by ring, show (K : ℝ) + N + 1 - M = N + K + 1 - M by ring,
    mul_comm ((K : ℝ) + 1)]

/-- **No single outcome is likely**: every hypergeometric weight is at most `2 √σ`. -/
lemma wt_le {K N M r : ℕ} (hM : M ≤ K + N) (hr : r ≤ M) :
    wt K N M r ≤ 2 * √(sg K N M) * ((K + N).choose M : ℕ) := by
  rcases le_or_gt ((r : ℝ) * (K + N + 2)) ((K + 1) * (M + 1)) with h | h
  · exact wt_le_left hM h
  · rw [wt_swap hr, sg_swap, add_comm K N]
    refine wt_le_left (by omega) ?_
    rw [Nat.cast_sub hr]
    nlinarith

/-- **An item seen with `d` places to go is rarely exactly the target.** -/
lemma pay_only_le (K N : ℕ) {d r s : ℕ} (hd : 1 ≤ d) (h : r + s + 1 + d = K + N + 1) :
    pay (only K) d (r + s + 1) r ≤
      2 * √(((K : ℝ) + N + 2) ^ 2 / ((K + 1) * (N + 1) * (d + 1))) := by
  have hM : r + s ≤ K + N := by omega
  have h1 := pay_closed K N d r s h
  have h2 := wt_le (r := r) hM (Nat.le_add_right r s)
  rw [wt, ite_eq_left (Nat.le_add_right r s), Nat.add_sub_cancel_left, ← h1] at h2
  have hc : (0 : ℝ) < ((K + N).choose (r + s) : ℕ) := by exact_mod_cast Nat.choose_pos hM
  have h3 : ((K + N + 1).choose (r + s + 1) : ℝ) * ((r + s : ℕ) + 1) =
      (K + N + 1) * ((K + N).choose (r + s) : ℕ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (K + N) (r + s)).symm
  have hdr : (d : ℝ) = K + N - (r + s : ℕ) := by
    have : ((r + s + 1 + d : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by rw [h]
    push_cast at this ⊢; linarith
  have hn : (0 : ℝ) < K + N + 1 := by positivity
  set p := pay (only K) d (r + s + 1) r
  set M : ℝ := ((r + s : ℕ) : ℝ) with hMdef
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- `p ≤ 2 √σ (M + 1) / n`
  have h4 : p * (K + N + 1) ≤ 2 * √(sg K N (r + s)) * (M + 1) := by
    refine le_of_mul_le_mul_right ?_ hc
    calc p * (K + N + 1) * ((K + N).choose (r + s) : ℕ)
        = p * ((K + N + 1).choose (r + s + 1) : ℕ) * (M + 1) := by
          rw [mul_assoc, ← h3]; ring
      _ ≤ 2 * √(sg K N (r + s)) * ((K + N).choose (r + s) : ℕ) * (M + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  refine le_of_mul_le_mul_right (h4.trans ?_) hn
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← Real.sqrt_sq (show 0 ≤ M + 1 by positivity), ← Real.sqrt_sq hn.le, ← Real.sqrt_mul',
    ← Real.sqrt_mul']
  · refine Real.sqrt_le_sqrt ?_
    have hden : (0 : ℝ) < (K : ℝ) + N + 1 - M := by linarith
    rw [sg, ← hMdef, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have e : (d : ℝ) + 1 = K + N + 1 - M := by rw [hdr]; ring
    rw [e]
    have hT : ((K : ℝ) + N + 2) * (M + 1) ≤ (K + N + 1) ^ 2 := by nlinarith
    have hpos : 0 ≤ ((K : ℝ) + N + 2) ^ 2 * ((K + 1) * (N + 1) * (K + N + 1 - M) * (M + 1)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hT hpos]
  · positivity
  · positivity

/-! ### The two bounds -/

lemma pay_only_le' (K N : ℕ) {d k r : ℕ} (hd : 1 ≤ d) (h : k + 1 + d = K + N + 1) (hr : r < k + 1) :
    pay (only K) d (k + 1) r ≤
      2 * √(((K : ℝ) + N + 2) ^ 2 / ((K + 1) * (N + 1) * (d + 1))) := by
  have := pay_only_le K N (d := d) (r := r) (s := k - r) hd (by omega)
  rwa [show r + (k - r) + 1 = k + 1 by omega] at this

/-- A bound for the last `d0` items that also bounds the chance at each earlier item is a bound
for the whole game. -/
lemma val_le_of (K N d0 : ℕ) (hd0 : 1 ≤ d0) {B : ℝ} (hB1 : (d0 : ℝ) / (K + N + 1) ≤ B)
    (hB2 : 2 * √(((K : ℝ) + N + 2) ^ 2 / ((K + 1) * (N + 1) * (d0 + 1))) ≤ B) :
    ∀ d, d0 ≤ d → ∀ k, k + d = K + N + 1 → val (only K) d k ≤ B := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => intro k h; exact (val_le_div K N d0 k h).trans hB1
  | succ d hd ih =>
    intro k h
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [val, div_le_iff₀ hk]
    calc _ ≤ ∑ _r ∈ range (k + 1), B := by
          refine sum_le_sum fun r hr ↦ max_le ?_ (ih (k + 1) (by omega))
          refine ((pay_only_le' K N (hd0.trans hd) (by omega) (mem_range.mp hr)).trans ?_).trans hB2
          have : (d0 : ℝ) ≤ d := by exact_mod_cast hd
          gcongr
      _ = B * (k + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- A window of half-width `w` contains at most `2 w + 1` ranks. -/
lemma window_card (c w : ℝ) (hw : 0 ≤ w) (m : ℕ) :
    ((#{r ∈ range m | |((r : ℕ) : ℝ) - c| ≤ w} : ℕ) : ℝ) ≤ 2 * w + 1 := by
  rcases Finset.eq_empty_or_nonempty {r ∈ range m | |((r : ℕ) : ℝ) - c| ≤ w} with h | ⟨r0, h0⟩
  · rw [h]; simp; linarith
  · have h1 := abs_le.mp (mem_filter.mp h0).2
    have hr0 : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
    have hcw : 0 ≤ c + w := by linarith [h1.2]
    have hsub : {r ∈ range m | |((r : ℕ) : ℝ) - c| ≤ w} ⊆ Icc ⌈c - w⌉₊ ⌊c + w⌋₊ := by
      intro r hr
      have h2 := abs_le.mp (mem_filter.mp hr).2
      exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith [h2.1]), Nat.le_floor (by linarith [h2.2])⟩
    have hab : ⌈c - w⌉₊ ≤ ⌊c + w⌋₊ := by
      have := mem_Icc.mp (hsub h0); omega
    have h3 := card_le_card hsub
    rw [Nat.card_Icc] at h3
    have h4 : ((⌊c + w⌋₊ + 1 - ⌈c - w⌉₊ : ℕ) : ℝ) = (⌊c + w⌋₊ : ℝ) + 1 - ⌈c - w⌉₊ := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h5 := Nat.floor_le hcw
    have h6 := Nat.le_ceil (c - w)
    calc _ ≤ ((⌊c + w⌋₊ + 1 - ⌈c - w⌉₊ : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ _ := by rw [h4]; linarith

/-- Chebyshev: the window carries at least three quarters of the mass. -/
lemma window_mass (K N : ℕ) {d k : ℕ} (h : k + 1 + d = K + N + 1) {w : ℝ} (hw : 0 < w)
    (hv : 4 * (d * ((K / (K + N)) * (1 - K / ((K : ℝ) + N)))) ≤ w ^ 2) :
    3 / 4 * ((k + 1) / (K + N + 1)) ≤
      ∑ r ∈ range (k + 1) with |((r : ℕ) : ℝ) - k * (K / (K + N))| ≤ w,
        pay (only K) d (k + 1) r := by
  set c : ℝ := k * (K / (K + N)) with hc
  have h1 := sum_pay K N d (k + 1) (by omega)
  have h2 := sum_pay_second K N d k h
  rw [← sum_filter_add_sum_filter_not (range (k + 1)) (fun r : ℕ ↦ |((r : ℕ) : ℝ) - c| ≤ w)] at h1
  have hw2 : 0 < w ^ 2 := by positivity
  have h3 : (∑ r ∈ range (k + 1) with ¬ |((r : ℕ) : ℝ) - c| ≤ w, pay (only K) d (k + 1) r) *
      w ^ 2 ≤ ∑ r ∈ range (k + 1), ((r : ℝ) - c) ^ 2 * pay (only K) d (k + 1) r := by
    rw [sum_mul]
    calc _ ≤ ∑ r ∈ range (k + 1) with ¬ |((r : ℕ) : ℝ) - c| ≤ w,
          ((r : ℝ) - c) ^ 2 * pay (only K) d (k + 1) r := by
          refine sum_le_sum fun r hr ↦ ?_
          obtain ⟨hr1, hr2⟩ := mem_filter.mp hr
          have hp := pay_only_nonneg K d (mem_range.mp hr1).le
          have : w ^ 2 ≤ ((r : ℝ) - c) ^ 2 := by
            rw [← sq_abs ((r : ℝ) - c)]
            exact pow_le_pow_left₀ hw.le (not_le.mp hr2).le 2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right this hp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ ↦
          mul_nonneg (sq_nonneg _) (pay_only_nonneg K d (mem_range.mp hr).le)
  have hm : (0 : ℝ) ≤ (k + 1) / (K + N + 1) := by positivity
  have h4 : (∑ r ∈ range (k + 1) with ¬ |((r : ℕ) : ℝ) - c| ≤ w, pay (only K) d (k + 1) r) ≤
      1 / 4 * ((k + 1) / (K + N + 1)) := by
    refine le_of_mul_le_mul_right (h3.trans (h2.trans ?_)) hw2
    nlinarith [mul_le_mul_of_nonneg_left hv hm]
  push_cast at h1
  linarith

/-- If the window is narrow compared with the number of items (`hD`) but wide enough for Chebyshev
(`hv`), then stopping only in the window wins at least half of the times that the target is among
the last `d ≤ D` items. -/
lemma val_ge (K N D : ℕ) {w : ℝ} (hw : 0 < w)
    (hv : 4 * (D * ((K / (K + N)) * (1 - K / ((K : ℝ) + N)))) ≤ w ^ 2)
    (hD : (D : ℝ) * (2 * w + 1) ≤ ((K : ℝ) + N + 2 - D) / 4) :
    ∀ d, d ≤ D → ∀ k, k + d = K + N + 1 → (d : ℝ) / (2 * (K + N + 1)) ≤ val (only K) d k := by
  have hγ : 0 ≤ (K : ℝ) / (K + N) * (1 - K / ((K : ℝ) + N)) := by
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (by positivity)
  intro d
  induction d with
  | zero => intro _ k _; simp [val]
  | succ d ih =>
    intro hdD k h
    have hdD' : (d : ℝ) + 1 ≤ D := by exact_mod_cast hdD
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (K : ℝ) + N + 1 := by positivity
    have hlo := ih (by omega) (k + 1) (by omega)
    have hhi := val_le_div K N d (k + 1) (by omega)
    set V := val (only K) d (k + 1) with hV
    have hV0 : 0 ≤ V := le_trans (by positivity) hlo
    have hmass := window_mass K N (d := d) (k := k) (by omega) hw
      (le_trans (by gcongr; linarith) hv)
    set c : ℝ := k * (K / (K + N)) with hc
    have hcard := window_card c w hw.le (k + 1)
    have hkn : (k : ℝ) + 1 = K + N + 1 - d := by
      have : ((k + (d + 1) : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by rw [h]
      push_cast at this; linarith
    -- what is lost by stopping in the window
    have hloss : (#{r ∈ range (k + 1) | |((r : ℕ) : ℝ) - c| ≤ w} : ℝ) * V ≤
        1 / 4 * ((k + 1) / (K + N + 1)) := by
      calc _ ≤ (2 * w + 1) * (d / (K + N + 1)) :=
            mul_le_mul hcard hhi hV0 (by linarith)
        _ ≤ (2 * w + 1) * (D / (K + N + 1)) := by gcongr; linarith
        _ = (D * (2 * w + 1)) / (K + N + 1) := by ring
        _ ≤ ((K + N + 2 - D) / 4) / (K + N + 1) := by gcongr
        _ ≤ _ := by rw [hkn, ← mul_div_assoc]; gcongr; linarith
    have hsum : (∑ r ∈ range (k + 1) with |((r : ℕ) : ℝ) - c| ≤ w, pay (only K) d (k + 1) r) +
        ((k + 1) - #{r ∈ range (k + 1) | |((r : ℕ) : ℝ) - c| ≤ w}) * V ≤
          ∑ r ∈ range (k + 1), max (pay (only K) d (k + 1) r) V := by
      rw [← sum_filter_add_sum_filter_not (range (k + 1)) (fun r : ℕ ↦ |((r : ℕ) : ℝ) - c| ≤ w)
        (fun r ↦ max (pay (only K) d (k + 1) r) V)]
      refine add_le_add (sum_le_sum fun r _ ↦ le_max_left _ _) ?_
      have e : ((k : ℝ) + 1) - #{r ∈ range (k + 1) | |((r : ℕ) : ℝ) - c| ≤ w} =
          #{r ∈ range (k + 1) | ¬ |((r : ℕ) : ℝ) - c| ≤ w} := by
        have := card_filter_add_card_filter_not (s := range (k + 1))
          (fun r : ℕ ↦ |((r : ℕ) : ℝ) - c| ≤ w)
        rw [card_range] at this
        have h' : ((#{r ∈ range (k + 1) | |((r : ℕ) : ℝ) - c| ≤ w} +
          #{r ∈ range (k + 1) | ¬ |((r : ℕ) : ℝ) - c| ≤ w} : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          rw [this]
        push_cast at h'; linarith
      rw [e, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun r _ ↦ le_max_right _ _
    rw [val, le_div_iff₀ hk]
    have e1 : ((d + 1 : ℕ) : ℝ) / (2 * (K + N + 1)) * (k + 1) =
        (d / (2 * (K + N + 1))) * (k + 1) + 1 / 2 * ((k + 1) / (K + N + 1)) := by
      push_cast; field_simp
    rw [e1]
    have := mul_le_mul_of_nonneg_right hlo hk.le
    nlinarith

/-- **The cube-root law.** With `K` better and `N` worse items, let `t` be the cube root of
`(K + 1)(N + 1)/(K + N + 2)`. The best chance of stopping exactly at the target is between
`1 / (64 t)` and `2 / t`. -/
theorem cube_root_bounds (K N : ℕ) {t : ℝ} (ht : 0 < t)
    (ht3 : t ^ 3 = ((K : ℝ) + 1) * (N + 1) / (K + N + 2)) :
    1 / (64 * t) ≤ val (only K) (K + N + 1) 0 ∧ val (only K) (K + N + 1) 0 ≤ 2 / t := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKN : 0 ≤ (K : ℝ) * N := mul_nonneg hK hN
  set T : ℝ := (K : ℝ) + N + 2 with hT
  have hT2 : 2 ≤ T := by linarith
  have hprod : ((K : ℝ) + 1) * (N + 1) = t ^ 3 * T := by
    rw [ht3]; field_simp
  have hn : (0 : ℝ) < (K : ℝ) + N + 1 := by linarith
  have ht34 : 3 / 4 ≤ t := by
    by_contra hc
    have h1 : t ^ 3 < (3 / 4) ^ 3 := pow_lt_pow_left₀ (not_le.mp hc) ht.le (by norm_num)
    have h2 : 1 / 2 * T ≤ t ^ 3 * T := by rw [← hprod]; nlinarith
    have h3 : 1 / 2 ≤ t ^ 3 := le_of_mul_le_mul_right h2 (by linarith)
    norm_num at h1; linarith
  constructor
  · -- lower bound
    rcases lt_or_ge (T / (16 * t)) 1 with hsmall | hbig
    · have h1 := one_div_le_val K N (d := K + N) (k := 0) (by omega)
      refine le_trans ?_ h1
      rw [div_lt_one (by positivity)] at hsmall
      rw [div_le_div_iff₀ (by positivity) hn]
      linarith
    · set D := ⌊T / (16 * t)⌋₊ with hD
      have hD1 : (D : ℝ) ≤ T / (16 * t) := Nat.floor_le (by positivity)
      have hD2 : T / (16 * t) < D + 1 := Nat.lt_floor_add_one _
      have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast Nat.le_floor (by exact_mod_cast hbig)
      have hDt : (D : ℝ) * t ≤ T / 16 := by
        rw [le_div_iff₀ (by positivity)] at hD1; linarith
      have hDT : (D : ℝ) ≤ T / 12 := by nlinarith
      have hDn : D ≤ K + N + 1 := by
        have : (D : ℝ) ≤ ((K + N + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hg : (K : ℝ) / (K + N) * (1 - K / ((K : ℝ) + N)) ≤ t ^ 3 / T := by
        rcases eq_or_lt_of_le (add_nonneg hK hN) with h0 | h0
        · rw [← h0]; simp only [div_zero, sub_zero, mul_one]; positivity
        · have e : (K : ℝ) / (K + N) * (1 - K / ((K : ℝ) + N)) = K * N / (K + N) ^ 2 := by
            field_simp; ring
          rw [e, div_le_div_iff₀ (by positivity) (by linarith)]
          have e2 : t ^ 3 * ((K : ℝ) + N) ^ 2 * T = (K + 1) * (N + 1) * (K + N) ^ 2 := by
            rw [hprod]; ring
          refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < T by linarith)
          rw [e2, hT]
          nlinarith [mul_nonneg (add_nonneg h0.le zero_le_one) (sq_nonneg ((K : ℝ) - N))]
      have hγ : 0 ≤ (K : ℝ) / (K + N) * (1 - K / ((K : ℝ) + N)) := by
        refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hmain := val_ge K N D (w := t / 2) (by positivity) (by
          calc 4 * ((D : ℝ) * ((K / (K + N)) * (1 - K / ((K : ℝ) + N))))
              ≤ 4 * (T / (16 * t) * (t ^ 3 / T)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hD1 hg hγ (by positivity)) (by norm_num)
            _ = (t / 2) ^ 2 := by field_simp; ring)
        (by nlinarith) D le_rfl (K + N + 1 - D) (by omega)
      have hmono := val_mono (only K) D (K + N + 1 - D) 0
      rw [zero_add, show D + (K + N + 1 - D) = K + N + 1 by omega] at hmono
      refine le_trans ?_ (hmain.trans hmono)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : T < (D + 1) * (16 * t) := by rwa [div_lt_iff₀ (by positivity)] at hD2
      nlinarith
  · -- upper bound
    rcases le_or_gt t 2 with h2 | h2
    · have h1 := val_le_div K N (K + N + 1) 0 (by omega)
      push_cast at h1
      rw [div_self hn.ne'] at h1
      exact h1.trans (by rw [le_div_iff₀ ht]; linarith)
    · have htT : t ≤ T := by
        have h3 : t ^ 3 * T ≤ T * T := by rw [← hprod, hT]; nlinarith
        have h4 : t ^ 3 ≤ T := le_of_mul_le_mul_right h3 (by linarith)
        nlinarith [mul_pos ht ht]
      set D := ⌊T / t⌋₊ with hD
      have hD1 : (D : ℝ) ≤ T / t := Nat.floor_le (by positivity)
      have hD2 : T / t < D + 1 := Nat.lt_floor_add_one _
      have hD0 : 1 ≤ D := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ ht]; linarith)
      have hDt : (D : ℝ) * t ≤ T := by rwa [le_div_iff₀ ht] at hD1
      have hDn : D ≤ K + N + 1 := by
        have : (D : ℝ) ≤ ((K + N + 1 : ℕ) : ℝ) := by
          push_cast
          have : (D : ℝ) * 2 ≤ T := by nlinarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
          linarith
        exact_mod_cast this
      refine val_le_of K N D hD0 ?_ ?_ (K + N + 1) hDn 0 (by omega)
      · rw [div_le_div_iff₀ hn ht]; linarith
      · rw [show (2 : ℝ) / t = 2 * √((1 / t) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]; ring]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
        rw [hprod, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : T < (D + 1) * t := by rwa [div_lt_iff₀ ht] at hD2
        nlinarith [mul_le_mul_of_nonneg_left h5.le (show 0 ≤ t ^ 2 * T by positivity)]

/-- **The cube-root law** for the `k`-th best of `n` items: the best chance of stopping exactly at
it is `(k (n + 1 - k) / (n + 1)) ^ (-1/3)`, up to a factor between `1/64` and `2`. -/
theorem bestProb_cube_root {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 / 64 * ((k : ℝ) * (n + 1 - k) / (n + 1)) ^ (-(1 / 3) : ℝ) ≤ bestProb k n ∧
      bestProb k n ≤ 2 * ((k : ℝ) * (n + 1 - k) / (n + 1)) ^ (-(1 / 3) : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - (K + 1), by omega⟩
  have e : ((K + 1 : ℕ) : ℝ) * (((K + N + 1 : ℕ) : ℝ) + 1 - ((K + 1 : ℕ) : ℝ)) /
      (((K + N + 1 : ℕ) : ℝ) + 1) = ((K : ℝ) + 1) * (N + 1) / (K + N + 2) := by
    push_cast
    congr 1 <;> ring
  rw [e, bestProb, Nat.add_sub_cancel]
  set v : ℝ := ((K : ℝ) + 1) * (N + 1) / (K + N + 2) with hv
  have hv0 : 0 < v := by positivity
  have h3 : (v ^ (1 / 3 : ℝ)) ^ 3 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
  have h := cube_root_bounds K N (Real.rpow_pos_of_pos hv0 _) h3
  rw [Real.rpow_neg hv0.le]
  refine ⟨le_trans (le_of_eq ?_) h.1, h.2.trans (le_of_eq ?_)⟩
  · field_simp
  · rw [div_eq_mul_inv]

end Secretary.ExactRank
