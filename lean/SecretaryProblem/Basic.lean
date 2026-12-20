/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# The secretary problem: basic quantities

Notation follows the report *The Secretary Problem* (Björk, Jonsson, Proença).
There are `n` items, observed at times `t = 1, …, n`.

* `f n t = t / n` is the probability that the candidate seen at time `t` is the
  best item overall (Equation (1) of the report).
* `p t t' = t / (t' (t' - 1))` is the probability that, after a candidate at time `t`,
  the next candidate appears at time `t'` (Equation (3)).
* `H n t = 1/t + 1/(t+1) + ⋯ + 1/(n-1)` is the tail of the harmonic series that
  appears in Theorem 3.1.

This file proves the algebraic facts that the report uses: the telescoping sum that
shows each row of the transition matrix sums to one (the "Verification" paragraph of
Section 2.1), and the identity `∑ p t t' f t' = (t/n) H n t` from the proof of
Theorem 3.1.
-/

open Finset

namespace Secretary

/-- `f n t = t / n`: the probability that a candidate seen at time `t` is the best of
all `n` items (Equation (1)). -/
noncomputable def f (n t : ℕ) : ℝ := t / n

/-- `p t t' = t / (t' (t' - 1))`: the probability that the next candidate after a
candidate at time `t` appears at time `t'` (Equation (3)). -/
noncomputable def p (t t' : ℕ) : ℝ := t / (t' * (t' - 1))

/-- The harmonic tail `H n t = ∑_{j = t}^{n - 1} 1 / j`. -/
noncomputable def H (n t : ℕ) : ℝ := ∑ j ∈ Ico t n, (1 : ℝ) / j

lemma f_nonneg (n t : ℕ) : 0 ≤ f n t := by
  unfold f; positivity

lemma f_pos {n t : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) : 0 < f n t := by
  unfold f
  have : (0 : ℝ) < t := by exact_mod_cast ht
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma f_le_one {n t : ℕ} (htn : t ≤ n) : f n t ≤ 1 := by
  unfold f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast htn

lemma p_nonneg {t t' : ℕ} (ht' : 1 ≤ t') : 0 ≤ p t t' := by
  unfold p
  have : (1 : ℝ) ≤ t' := by exact_mod_cast ht'
  have : (0 : ℝ) ≤ (t' : ℝ) - 1 := by linarith
  positivity

lemma H_nonneg (n t : ℕ) : 0 ≤ H n t := by
  unfold H
  exact sum_nonneg fun j _ => by positivity

@[simp] lemma H_self (n : ℕ) : H n n = 0 := by simp [H]

/-- The harmonic tail decreases as its starting point grows. -/
lemma H_antitone (n : ℕ) {s t : ℕ} (hst : s ≤ t) : H n t ≤ H n s := by
  unfold H
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ico_subset_Ico_left hst
  · intro j _ _; positivity

/-- Peeling off the first term: `H n t = 1/t + H n (t + 1)` when `t < n`. -/
lemma H_eq_add {n t : ℕ} (htn : t < n) : H n t = 1 / t + H n (t + 1) := by
  unfold H
  rw [sum_eq_sum_Ico_succ_bot htn]

/-- Telescoping (partial fractions): `∑_{t' = t+1}^{m} 1/(t'(t'-1)) = 1/t - 1/m`. -/
lemma sum_inv_mul_pred {t : ℕ} (ht : 1 ≤ t) :
    ∀ m, t ≤ m → ∑ t' ∈ Ioc t m, (1 : ℝ) / (t' * (t' - 1)) = 1 / t - 1 / m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm, ih]
    have : (1 : ℝ) ≤ m := by exact_mod_cast le_trans ht hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith
    push_cast
    rw [show (m : ℝ) + 1 - 1 = m by ring]
    field_simp
    ring

/-- The transition probabilities out of a candidate at time `t` to the later
candidates `t' ∈ (t, m]` add up to `1 - t/m` (Section 2.1, "Verification"). -/
lemma sum_p {t : ℕ} (ht : 1 ≤ t) {m : ℕ} (hm : t ≤ m) :
    ∑ t' ∈ Ioc t m, p t t' = 1 - (t : ℝ) / m := by
  have h := sum_inv_mul_pred ht m hm
  unfold p
  have ht0 : (t : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  calc ∑ t' ∈ Ioc t m, (t : ℝ) / (t' * (t' - 1))
      = (t : ℝ) * ∑ t' ∈ Ioc t m, (1 : ℝ) / (t' * (t' - 1)) := by
        rw [mul_sum]; congr 1; ext t'; ring
    _ = 1 - (t : ℝ) / m := by rw [h]; field_simp

/-- Each row of the transition matrix in the observation phase sums to one:
`∑_{t'=t+1}^n p_{t,t'} + p_{t,L} = 1` with `p_{t,L} = t/n`. -/
theorem row_sum_observation {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ∑ t' ∈ Ioc t n, p t t' + f n t = 1 := by
  rw [sum_p ht htn, f]; ring

/-- Reindexing `t' ↦ t' - 1`: `∑_{t' = t+1}^{m} 1/(t' - 1) = ∑_{j = t}^{m-1} 1/j`. -/
lemma sum_inv_pred (t : ℕ) :
    ∀ m, t ≤ m → ∑ t' ∈ Ioc t m, (1 : ℝ) / ((t' : ℝ) - 1) = ∑ j ∈ Ico t m, (1 : ℝ) / j := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm, sum_Ico_succ_top hm, ih]
    push_cast
    ring_nf

/-- The identity behind Theorem 3.1: `∑_{t' = s+1}^{n} p_{t,t'} f(t') = (t/n) H n s`. For
`t ≤ s` it is the probability that, after a candidate at time `t`, the next candidate comes
at a time in `(s, n]` and is the best item. As an identity it holds for every `t`. -/
lemma sum_p_mul_f {n t s : ℕ} (hs : s ≤ n) (hst : 1 ≤ s) :
    ∑ t' ∈ Ioc s n, p t t' * f n t' = (t : ℝ) / n * H n s := by
  have key : ∀ t' ∈ Ioc s n, p t t' * f n t' = (t : ℝ) / n * (1 / ((t' : ℝ) - 1)) := by
    intro t' ht'
    have h2 : 2 ≤ t' := by have := (mem_Ioc.mp ht').1; omega
    have h1 : (2 : ℝ) ≤ t' := by exact_mod_cast h2
    have : (t' : ℝ) - 1 ≠ 0 := by linarith
    have : (t' : ℝ) ≠ 0 := by linarith
    unfold p f
    field_simp
  rw [sum_congr rfl key, ← mul_sum, sum_inv_pred s n hs, H]

/-- The special case `s = t` used in the report:
`∑_{t' = t+1}^{n} p_{t,t'} f(t') = f(t) H n t`. -/
lemma sum_p_mul_f_self {n t : ℕ} (htn : t ≤ n) (ht : 1 ≤ t) :
    ∑ t' ∈ Ioc t n, p t t' * f n t' = f n t * H n t :=
  sum_p_mul_f htn ht

end Secretary
