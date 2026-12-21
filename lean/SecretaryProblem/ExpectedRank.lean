/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.RankReward

/-!
# The expected rank of the chosen item is at most 4

Instead of asking for the very best item, try to make the *average rank* of the chosen item as
small as possible (`1` is the best). A fixed position gives `(n + 1)/2` on average
(`expected_rank_first`), which grows with `n`. Lindley (1961) studied the optimal rule, and
Chow, Moriguti, Robbins and Samuels (1964) proved that its expected rank stays bounded: it
tends to `3.8695…` as `n → ∞`. This file proves a clean bound for every `n`:

* `expected_rank_le_four`: for every number of items there is a rule, which sees only relative
  ranks, whose chosen item has expected rank at most `4`.

A rule that never stops counts as rank `n + 1`, worse than the last item, so the bound does not
come from skipping. (The optimal rule always stops, see `optRule_last`.)

The proof. Let `c k` be the optimal expected rank after `k` rejected items.

* `pay_lin`: an item of relative rank `r` among the first `m` has expected rank
  `r (n + 1)/(m + 1)`.
* `cost_step`: hence, with `m = k + 1`, `T = c (k + 1)` and `N = n + 1`,
  `c k ≤ T (1 + 1/(2m)) - T² (m + 1)/(2 m N)`.
* `cost_mul_le`: by backward induction `c k · (√(k n) + 1 - k) ≤ n + 1`. The function
  `√(k n) - k` solves the continuous version of the recursion for `1/c`.
* At `k = ⌊n/4⌋` the second factor is at least `(n + 1)/4`, so `c k ≤ 4`, and `c 0 ≤ c k`
  because the first `k` items can always be rejected.
-/

open Finset Equiv
open scoped Nat

namespace Secretary

/-- The reward `n - r` for final rank `r` (`0` is the best). With ranks counted from `1`, it is
`n + 1` minus the rank. -/
noncomputable def lin (n r : ℕ) : ℝ := n - r

/-- An item of relative rank `r + 1` among the first `m` has expected final rank
`(r + 1)(n + 1)/(m + 1)`, counting from `1`. -/
lemma pay_lin {n : ℕ} : ∀ d m r, m + d = n →
    pay (lin n) d m r = (n : ℝ) + 1 - (r + 1) * ((n + 1) / (m + 1)) := by
  intro d
  induction d with
  | zero =>
    rintro m r rfl
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [pay, lin, Nat.add_zero]
    rw [div_self this]
    ring
  | succ d ih =>
    intro m r hm
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [pay, ih (m + 1) (r + 1) (by omega), ih (m + 1) r (by omega)]
    push_cast
    field_simp
    ring

/-! ### One step of the recursion -/

/-- For `0 ≤ s ≤ m + 1`, the sum of `(s - 1)⁺, …, (s - m)⁺` is at least `s (s - 1)/2`. -/
lemma sum_pos_part_ge (m : ℕ) : ∀ s : ℝ, 0 ≤ s → s ≤ m + 1 →
    s * (s - 1) / 2 ≤ ∑ r ∈ range m, max (s - (r + 1)) 0 := by
  induction m with
  | zero =>
    intro s h0 h1
    simp only [range_zero, sum_empty]
    push_cast at h1
    nlinarith
  | succ m ih =>
    intro s h0 h1
    by_cases h : s ≤ m + 1
    · rw [sum_range_succ]
      exact (ih s h0 h).trans (le_add_of_nonneg_right (le_max_right _ _))
    · push_cast at h1
      have hs : ∀ j : ℕ, ∑ r ∈ range j, (s - ((r : ℝ) + 1)) = j * s - j * (j + 1) / 2 := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj => rw [sum_range_succ, ihj]; push_cast; ring
      refine le_trans ?_ (sum_le_sum fun r _ ↦ le_max_left (s - ((r : ℝ) + 1)) 0)
      rw [hs]
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - (m + 1))
        (by linarith : (0 : ℝ) ≤ m + 1 + 1 - s)]

lemma val_lin_le {n : ℕ} : ∀ d k, k + d = n → val (lin n) d k ≤ (n : ℝ) + 1 := by
  intro d
  induction d with
  | zero => intro k _; rw [val]; positivity
  | succ d ih =>
    intro k hk
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    rw [val, div_le_iff₀ hk0]
    calc _ ≤ ∑ _r ∈ range (k + 1), ((n : ℝ) + 1) := sum_le_sum fun r _ ↦ max_le (by
          rw [pay_lin d (k + 1) r (by omega)]
          have : (0 : ℝ) ≤ (r + 1) * ((n + 1) / ((k + 1 : ℕ) + 1)) := by positivity
          linarith) (ih (k + 1) (by omega))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The optimal expected rank after `k` rejected items, with `d` items left. -/
noncomputable def cost (n d k : ℕ) : ℝ := n + 1 - val (lin n) d k

lemma cost_nonneg {n d k : ℕ} (h : k + d = n) : 0 ≤ cost n d k :=
  sub_nonneg.mpr (val_lin_le d k h)

lemma cost_le (n d k : ℕ) : cost n d k ≤ n + 1 := by
  have := val_nonneg (lin n) d k
  unfold cost; linarith

/-- **One step.** With `m = k + 1` and `T` the cost after one more rejection,
`c k ≤ T (1 + 1/(2m)) - T² (m + 1)/(2 m (n + 1))`. -/
lemma cost_step {n d k : ℕ} (h : k + (d + 1) = n) :
    cost n (d + 1) k ≤ cost n d (k + 1) * (1 + 1 / (2 * (k + 1))) -
      cost n d (k + 1) ^ 2 * ((k : ℝ) + 2) / (2 * (k + 1) * (n + 1)) := by
  set T := cost n d (k + 1) with hT
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hm : (0 : ℝ) < k + 1 := by positivity
  have hm2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hT0 : 0 ≤ T := cost_nonneg (by omega)
  have hTN : T ≤ n + 1 := cost_le n d (k + 1)
  -- `α` is the expected final rank of the best item so far, and `s = T/α`.
  set α : ℝ := ((n : ℝ) + 1) / (k + 2) with hα
  have hα0 : 0 < α := by positivity
  set s := T / α with hs
  have hTs : T = α * s := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
    rw [hs, div_le_iff₀ hα0]
    have : (((k + 1 : ℕ) : ℝ) + 1) * α = n + 1 := by rw [hα]; push_cast; field_simp; ring
    rw [this]; exact hTN
  have hsum := mul_le_mul_of_nonneg_left (sum_pos_part_ge (k + 1) s hs0 hs1) hα0.le
  have hterm : ∀ r ∈ range (k + 1),
      max (pay (lin n) d (k + 1) r) (val (lin n) d (k + 1)) =
        (n + 1 - T) + α * max (s - ((r : ℝ) + 1)) 0 := fun r _ ↦ by
    have hv : val (lin n) d (k + 1) = n + 1 - T := by rw [hT, cost]; ring
    have hp : pay (lin n) d (k + 1) r = (n + 1 - T) + α * (s - ((r : ℝ) + 1)) := by
      rw [pay_lin d (k + 1) r (by omega), mul_sub, ← hTs, hα]
      push_cast
      ring
    rw [hv, hp, mul_max_of_nonneg _ _ hα0.le, mul_zero, ← max_add_add_left, add_zero]
  have hval : val (lin n) (d + 1) k =
      (n + 1 - T) + α * (∑ r ∈ range (k + 1), max (s - ((r : ℝ) + 1)) 0) / (k + 1) := by
    rw [val, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hdiv := div_le_div_of_nonneg_right hsum hm.le
  have e : α * (s * (s - 1) / 2) / (k + 1) =
      T ^ 2 * ((k : ℝ) + 2) / (2 * (k + 1) * (n + 1)) - T * (1 / (2 * (k + 1))) := by
    rw [hs, hα]
    field_simp
  rw [cost, hval]
  linarith

/-! ### The bound -/

/-- The induction step for `cost_mul_le`: with `x = T/N` and `z = 1/(2m) - x (m + 1)/(2m)`, the
new cost is at most `N x (1 + z)` while `x g ≤ 1 - z`, and `(1 + z)(1 - z) ≤ 1`. -/
lemma step_bound_real {T N m g g' c : ℝ} (hN : 0 < N) (hm : 1 ≤ m) (hT : 0 ≤ T) (hg : 0 ≤ g)
    (hg' : T * g' ≤ N) (hgg : g ≤ g' * (1 - 1 / (2 * m)) + (m + 1) / (2 * m))
    (hc : c ≤ T * (1 + 1 / (2 * m)) - T ^ 2 * (m + 1) / (2 * m * N)) : c * g ≤ N := by
  have hm0 : 0 < m := by linarith
  set z := 1 / (2 * m) - T / N * ((m + 1) / (2 * m)) with hz
  have hcz : c ≤ T * (1 + z) := by
    refine hc.trans (le_of_eq ?_)
    rw [hz]; field_simp; ring
  have hTg : T * g ≤ N * (1 - z) := by
    have h1 : 0 ≤ 1 - 1 / (2 * m) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    calc T * g ≤ T * (g' * (1 - 1 / (2 * m)) + (m + 1) / (2 * m)) :=
          mul_le_mul_of_nonneg_left hgg hT
      _ = T * g' * (1 - 1 / (2 * m)) + T * ((m + 1) / (2 * m)) := by ring
      _ ≤ N * (1 - 1 / (2 * m)) + T * ((m + 1) / (2 * m)) := by
          linarith [mul_le_mul_of_nonneg_right hg' h1]
      _ = N * (1 - z) := by rw [hz]; field_simp; ring
  have h2 : c * g ≤ T * g * (1 + z) := by
    calc c * g ≤ T * (1 + z) * g := mul_le_mul_of_nonneg_right hcz hg
      _ = T * g * (1 + z) := by ring
  rcases le_total 0 (1 + z) with h | h
  · have h3 := mul_le_mul_of_nonneg_right hTg h
    nlinarith [mul_nonneg hN.le (sq_nonneg z)]
  · have h3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hT hg) h
    linarith

/-- `√k ≤ √(k + 1) (1 - 1/(2(k + 1)))`. -/
lemma sqrt_step (k : ℕ) :
    Real.sqrt k ≤ Real.sqrt (k + 1) * (1 - 1 / (2 * ((k : ℝ) + 1))) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have e : 1 - 1 / (2 * ((k : ℝ) + 1)) = (2 * k + 1) / (2 * (k + 1)) := by field_simp; ring
  rw [e]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hk.le, div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

/-- **Backward induction.** `c k · (√(k n) + 1 - k) ≤ n + 1`. -/
theorem cost_mul_le {n : ℕ} : ∀ d k, k + d = n →
    cost n d k * (Real.sqrt k * Real.sqrt n + 1 - k) ≤ n + 1 := by
  intro d
  induction d with
  | zero =>
    rintro k rfl
    rw [Nat.add_zero, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    simp [cost, val]
  | succ d ih =>
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    have hg : (0 : ℝ) ≤ Real.sqrt k * Real.sqrt n + 1 - k := by
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkn) (Real.sqrt_nonneg k)
      rw [Real.mul_self_sqrt (Nat.cast_nonneg k)] at h1
      linarith
    have hprev := ih (k + 1) (by omega)
    push_cast at hprev
    have hstep := cost_step hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
    refine step_bound_real (m := (k : ℝ) + 1) (by positivity) hk1
      (cost_nonneg (show k + 1 + d = n by omega)) hg hprev ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_right (sqrt_step k) (Real.sqrt_nonneg n)
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have e : (Real.sqrt (k + 1) * Real.sqrt n + 1 - (k + 1)) * (1 - 1 / (2 * ((k : ℝ) + 1))) +
          ((k : ℝ) + 1 + 1) / (2 * (k + 1)) =
          Real.sqrt (k + 1) * (1 - 1 / (2 * ((k : ℝ) + 1))) * Real.sqrt n + 1 - k := by
        field_simp; ring
      rw [e]
      linarith
    · rw [show (k : ℝ) + 1 + 1 = k + 2 by ring]
      exact hstep

lemma cost_zero_le {n : ℕ} : ∀ k d, k + d = n → cost n n 0 ≤ cost n d k := by
  intro k
  induction k with
  | zero => rintro d rfl; rw [Nat.zero_add]
  | succ k ih =>
    intro d hd
    refine (ih (d + 1) (by omega)).trans ?_
    unfold cost
    linarith [val_succ_le (lin n) d k]

/-- **The optimal expected rank is at most `4`, whatever the number of items.** -/
theorem cost_le_four (n : ℕ) : cost n n 0 ≤ 4 := by
  rcases Nat.eq_zero_or_pos (n / 4) with h0 | hk
  · have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    linarith [cost_le n n 0]
  · set k := n / 4 with hkdef
    refine (cost_zero_le k (n - k) (by omega)).trans ?_
    have hc := cost_mul_le (n := n) (n - k) k (by omega)
    have hc0 : 0 ≤ cost n (n - k) k := cost_nonneg (by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (4 : ℝ) * k ≤ n := by exact_mod_cast (show 4 * k ≤ n by omega)
    have h5 : (n : ℝ) ≤ 4 * k + 3 := by exact_mod_cast (show n ≤ 4 * k + 3 by omega)
    -- `(n + 4k - 3)² ≤ 16 k n`, so `√(k n) + 1 - k ≥ (n + 1)/4`.
    have hsq : ((n : ℝ) + 4 * k - 3) / 4 ≤ Real.sqrt k * Real.sqrt n := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n - 4 * k)
        (by linarith : (0 : ℝ) ≤ 4 * k + 3 - n)]
    have h6 : cost n (n - k) k * (((n : ℝ) + 1) / 4) ≤ n + 1 :=
      (mul_le_mul_of_nonneg_left (by linarith) hc0).trans hc
    have hN : (0 : ℝ) < n + 1 := by positivity
    by_contra h
    nlinarith [mul_pos (sub_pos.mpr (not_le.mp h)) hN]

/-! ### In terms of rules -/

open Classical in
/-- The rank (`1` is the best) of the item that the rule `S` stops at, if it starts at position
`k` and may look at `d` items. Never stopping counts as rank `n + 1`. -/
noncomputable def chosenRank (S : Rule) {n : ℕ} (σ : Perm (Fin n)) : ℕ → ℕ → ℝ
  | 0, _ => n + 1
  | d + 1, k => if S k n σ then rk σ k + 1 else chosenRank S σ d (k + 1)

lemma chosenRank_eq (S : Rule) {n : ℕ} (σ : Perm (Fin n)) :
    ∀ d k, chosenRank S σ d k = 1 * (n + 1) + reward (lin n) S σ d k * (-1) := by
  intro d
  induction d with
  | zero => intro k; simp [chosenRank, reward]
  | succ d ih =>
    intro k
    rw [chosenRank, reward]
    split_ifs
    · unfold lin; ring
    · exact ih (k + 1)

lemma E_chosenRank (S : Rule) (n : ℕ) :
    E n (fun σ ↦ chosenRank S σ n 0) = n + 1 - E n (fun σ ↦ reward (lin n) S σ n 0) := by
  rw [E_congr fun σ ↦ chosenRank_eq S σ n 0, E_add, E_mul_const, E_mul_const, E_one]
  ring

/-- The rule `optRule (lin n) n` has the smallest expected rank among all adapted rules. -/
theorem expected_rank_optimal (n : ℕ) :
    E n (fun σ ↦ chosenRank (optRule (lin n) n) σ n 0) = cost n n 0 ∧
      ∀ S : Rule, Adapted S → cost n n 0 ≤ E n (fun σ ↦ chosenRank S σ n 0) := by
  obtain ⟨h1, h2⟩ := rank_optimal (lin n) n
  refine ⟨by rw [E_chosenRank, h1, cost], fun S hS ↦ ?_⟩
  rw [E_chosenRank, cost]
  linarith [h2 S hS]

/-- **Expected rank at most 4.** However many items there are, some rule that decides from the
relative ranks seen so far picks an item whose expected rank is at most `4`. -/
theorem expected_rank_le_four (n : ℕ) :
    ∃ S : Rule, Adapted S ∧ E n (fun σ ↦ chosenRank S σ n 0) ≤ 4 :=
  ⟨optRule (lin n) n, adapted_optRule _ n,
    (expected_rank_optimal n).1.trans_le (cost_le_four n)⟩

/-- The optimal rule never ends without an item: it accepts the last one. -/
lemma optRule_last {n k : ℕ} (hk : k + 1 = n) (σ : Perm (Fin n)) :
    optRule (lin n) n k n σ := by
  unfold optRule
  rw [show n - (k + 1) = 0 by omega]
  have h : (relRank σ k : ℝ) ≤ n := by
    exact_mod_cast (relRank_le σ k).trans (show k ≤ n by omega)
  simp only [val, pay, lin]
  linarith

/-- For comparison: taking the first item gives expected rank `(n + 1)/2`. -/
theorem expected_rank_first {n : ℕ} (hn : 1 ≤ n) :
    E n (fun σ ↦ chosenRank (fun _ _ _ ↦ True) σ n 0) = ((n : ℝ) + 1) / 2 := by
  obtain ⟨d, hd⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have h := E_local_mul_rk (lin n) (k := 0) (d := d) (n := n) (by omega) (g := fun _ _ ↦ 1)
    (fun _ _ _ ↦ rfl)
  have hr : ∀ σ : Perm (Fin n), chosenRank (fun _ _ _ ↦ True) σ n 0 =
      1 * (n + 1) + 1 * lin n (rk σ 0) * (-1) := fun σ ↦ by
    have : ∀ e, e = d + 1 → chosenRank (fun _ _ _ ↦ True) σ e 0 = rk σ 0 + 1 := by
      rintro e rfl; simp [chosenRank]
    rw [this n hd, lin]
    ring
  have hz : ∀ σ : Perm (Fin n), 1 * pay (lin n) d (0 + 1) (relRank σ 0) =
      1 * pay (lin n) d (0 + 1) 0 := fun σ ↦ by
    rw [show relRank σ 0 = 0 from Nat.le_zero.mp (relRank_le σ 0)]
  rw [E_congr hr, E_add, E_mul_const, E_mul_const, h, E_congr hz, E_mul_const, E_one,
    pay_lin d (0 + 1) 0 (by omega)]
  push_cast
  ring

end Secretary
