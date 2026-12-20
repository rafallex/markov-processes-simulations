/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Optimal

/-!
# The Markov chain and its transition matrix

The report models the decision process as a Markov chain on the states
`S = {1, …, n, W, L}`: candidate states `1, …, n`, a win state `W` and a lose state `L`.
Here a candidate state for item `t` is stored as `Sum.inl i` with `i : Fin n` and
`t = i + 1`, and `W`, `L` are `Sum.inr true`, `Sum.inr false`.

This file

* defines the transition matrix `P n s` of Equation (4) for an observation phase of
  length `s`, and proves that it is a stochastic matrix (`P_nonneg`, `P_row_sum`) in which
  `W` and `L` are absorbing (`P_absorbing`);
* checks that the matrix printed in the report for `n = 5`, `t* = 2` is exactly `P 5 2`
  (`P_example`);
* proves the claim of Section 4 (Chapman–Kolmogorov): starting from the first candidate,
  the probability mass in `W` after `s + 1` or more steps is the probability that the
  threshold rule wins (`win_after_steps`), and so it is maximised at `s = t*`.
-/

open Finset Matrix

namespace Secretary

/-- The states of the chain: `Sum.inl i` is the candidate state for item `i + 1`;
`Sum.inr true` is `W` and `Sum.inr false` is `L`. -/
abbrev State (n : ℕ) := Fin n ⊕ Bool

/-- The win state `W`. -/
abbrev W {n : ℕ} : State n := Sum.inr true

/-- The lose state `L`. -/
abbrev L {n : ℕ} : State n := Sum.inr false

/-- The transition matrix of Equation (4) when the first `s` items are observed
(`s` plays the role of `t*`). -/
noncomputable def P (n s : ℕ) : Matrix (State n) (State n) ℝ := fun a b =>
  match a, b with
  | Sum.inl i, Sum.inl j => if (i : ℕ) + 1 ≤ s ∧ (i : ℕ) < j then p (i + 1) (j + 1) else 0
  | Sum.inl i, Sum.inr true => if (i : ℕ) + 1 ≤ s then 0 else f n (i + 1)
  | Sum.inl i, Sum.inr false => if (i : ℕ) + 1 ≤ s then f n (i + 1) else 1 - f n (i + 1)
  | Sum.inr x, Sum.inr y => if x = y then 1 else 0
  | Sum.inr _, Sum.inl _ => 0

/-- A sum over the candidate states `j` with `t < j + 1 ≤ n` is a sum over `t' ∈ (t, n]`. -/
lemma sum_fin_ite (n t : ℕ) (F : ℕ → ℝ) :
    ∑ j : Fin n, (if t < (j : ℕ) + 1 then F ((j : ℕ) + 1) else 0) = ∑ t' ∈ Ioc t n, F t' := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if t < j + 1 then F (j + 1) else 0) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases le_or_gt t n with htn | htn
    · rw [sum_Ioc_succ_top htn, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), Ioc_eq_empty (by omega), Ioc_eq_empty (by omega)]
      simp

lemma P_nonneg (n s : ℕ) (a b : State n) : 0 ≤ P n s a b := by
  rcases a with i | x <;> rcases b with j | y
  · simp only [P]; split_ifs
    · exact p_nonneg (by omega)
    · exact le_rfl
  · have := f_le_one (show (i : ℕ) + 1 ≤ n by omega)
    have := f_nonneg n ((i : ℕ) + 1)
    cases y <;> simp only [P] <;> split_ifs <;> linarith
  · simp [P]
  · simp only [P]; split_ifs <;> norm_num

/-- Every row of the transition matrix sums to one. -/
theorem P_row_sum (n s : ℕ) (a : State n) : ∑ b, P n s a b = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  rcases a with i | x
  · by_cases hs : (i : ℕ) + 1 ≤ s
    · have h := row_sum_observation (n := n) (t := (i : ℕ) + 1) (by omega) (by omega)
      have hsum : ∑ j : Fin n, P n s (Sum.inl i) (Sum.inl j)
          = ∑ t' ∈ Ioc ((i : ℕ) + 1) n, p ((i : ℕ) + 1) t' := by
        rw [← sum_fin_ite]
        apply sum_congr rfl
        intro j _
        simp only [P, hs, true_and]
        by_cases hij : (i : ℕ) < j
        · rw [ite_eq_left hij, ite_eq_left (by omega)]
        · rw [ite_eq_right hij, ite_eq_right (by omega)]
      rw [hsum]
      simp only [P, hs, ite_true]
      linarith
    · have hsum : ∑ j : Fin n, P n s (Sum.inl i) (Sum.inl j) = 0 := by
        apply sum_eq_zero; intro j _; simp [P, hs]
      rw [hsum]
      simp only [P, hs, ite_false]
      ring
  · cases x <;> simp [P]

/-! ### The example in the report: `n = 5`, `t* = 2` -/

/-- The transition matrix printed in the report for `n = 5` and `t* = 2`, with rows and
columns in the order `1, 2, 3, 4, 5, W, L`. -/
noncomputable def reportMatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  !![0, 1/2, 1/6, 1/12, 1/20, 0, 1/5;
     0, 0, 1/3, 1/6, 1/10, 0, 2/5;
     0, 0, 0, 0, 0, 3/5, 2/5;
     0, 0, 0, 0, 0, 4/5, 1/5;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- The report's ordering of the states `1, 2, 3, 4, 5, W, L`. -/
def reportIndex : State 5 → Fin 7
  | Sum.inl i => Fin.castAdd 2 i
  | Sum.inr true => 5
  | Sum.inr false => 6

/-- The matrix in the report's example is exactly the transition matrix `P 5 2`. -/
theorem P_example (a b : State 5) : P 5 2 a b = reportMatrix (reportIndex a) (reportIndex b) := by
  rcases a with i | x <;> rcases b with j | y
  · fin_cases i <;> fin_cases j <;> norm_num [P, p, reportMatrix, reportIndex]
  · fin_cases i <;> cases y <;> norm_num [P, f, reportMatrix, reportIndex]
  · cases x <;> fin_cases j <;> norm_num [P, reportMatrix, reportIndex]
  · cases x <;> cases y <;> norm_num [P, reportMatrix, reportIndex]

/-! ### Chapman–Kolmogorov: the win probability after `s + 1` steps -/

/-- `(P^k) a W`: the probability of being in `W` after `k` steps from state `a`. -/
lemma pow_succ_apply (n s k : ℕ) (a : State n) :
    (P n s ^ (k + 1)) a W = ∑ b, P n s a b * (P n s ^ k) b W := by
  rw [pow_succ']
  exact Matrix.mul_apply

/-- `W` and `L` are absorbing: `p_{W,W} = p_{L,L} = 1`. -/
lemma P_absorbing (n s : ℕ) : P n s W W = 1 ∧ P n s L L = 1 := by
  simp [P]

/-- After any number of steps, `W` stays in `W` and `L` never reaches `W`. -/
lemma pow_absorbing (n s : ℕ) :
    ∀ k, (P n s ^ k) W W = 1 ∧ (P n s ^ k) L W = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ_apply, pow_succ_apply, Fintype.sum_sum_type, Fintype.sum_bool,
      Fintype.sum_sum_type, Fintype.sum_bool, ih.1, ih.2]
    simp [P]

/-- From a candidate state for item `t = i + 1`, after `k` steps with `k ≥ 1` and
`k + i ≥ s + 1`, the probability of being in `W` is the probability that the threshold
rule wins from `t`. -/
lemma pow_cand (n s : ℕ) :
    ∀ k, ∀ i : Fin n, 1 ≤ k → s + 1 ≤ k + i →
      (P n s ^ k) (Sum.inl i) W = u (threshold s) n ((i : ℕ) + 1) := by
  intro k
  induction k with
  | zero => intro i h; omega
  | succ k ih =>
    intro i _ hk
    rw [pow_succ_apply, Fintype.sum_sum_type, Fintype.sum_bool, (pow_absorbing n s k).1,
      (pow_absorbing n s k).2, mul_zero, add_zero, mul_one]
    by_cases hs : (i : ℕ) + 1 ≤ s
    · -- observation phase: the chain moves on to a later candidate
      have hk1 : 1 ≤ k := by omega
      have hsum : ∑ j : Fin n, P n s (Sum.inl i) (Sum.inl j) * (P n s ^ k) (Sum.inl j) W
          = ∑ t' ∈ Ioc ((i : ℕ) + 1) n, p ((i : ℕ) + 1) t' * u (threshold s) n t' := by
        rw [← sum_fin_ite]
        apply sum_congr rfl
        intro j _
        simp only [P, hs, true_and]
        by_cases hij : (i : ℕ) < j
        · rw [ite_eq_left hij, ite_eq_left (by omega), ih j hk1 (by omega)]
        · rw [ite_eq_right hij, ite_eq_right (by omega), zero_mul]
      rw [hsum]
      simp only [P, hs, ite_true, add_zero]
      rw [u_eq]
      simp [threshold, show ¬ s < (i : ℕ) + 1 by omega]
    · -- selection phase: the chain is absorbed at the next step
      have hsum : ∑ j : Fin n, P n s (Sum.inl i) (Sum.inl j) * (P n s ^ k) (Sum.inl j) W = 0 := by
        apply sum_eq_zero; intro j _; simp [P, hs]
      rw [hsum, u_threshold_sel (by omega)]
      simp [P, hs]

/-- The initial distribution `π⁽⁰⁾ = (1, 0, …, 0)`: we start at the first candidate. -/
noncomputable def π₀ {n : ℕ} (hn : 1 ≤ n) : State n → ℝ := Pi.single (Sum.inl ⟨0, hn⟩) 1

/-- **Section 4 (Chapman–Kolmogorov).** With `π⁽ᵏ⁾ = π⁽⁰⁾ Pᵏ`, the mass in the win state
after `s + 1` or more transitions is the probability that the threshold rule with
observation phase `s` picks the best item. -/
theorem win_after_steps {n s k : ℕ} (hn : 1 ≤ n) (hk : s + 1 ≤ k) :
    vecMul (π₀ hn) (P n s ^ k) W = winProb n s := by
  have hrow : vecMul (π₀ hn) (P n s ^ k) W = (P n s ^ k) (Sum.inl ⟨0, hn⟩) W := by
    simp [vecMul, dotProduct, π₀, Pi.single_apply]
  rw [hrow, pow_cand n s k ⟨0, hn⟩ (by omega) (by simpa using hk)]
  rfl

/-- In closed form: `π⁽ˢ⁺¹⁾(W) = (s/n) (1/s + ⋯ + 1/(n-1))` for `1 ≤ s ≤ n`. -/
theorem win_after_steps_eq {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) :
    vecMul (π₀ hn) (P n s ^ (s + 1)) W = (s : ℝ) / n * H n s := by
  rw [win_after_steps hn le_rfl, winProb_eq hsn, ite_eq_right (by omega)]

/-- `t*` maximises `π⁽ˢ⁺¹⁾(W)` over all observation lengths `s`. -/
theorem win_after_steps_le_tstar {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    vecMul (π₀ hn) (P n s ^ (s + 1)) W ≤ vecMul (π₀ hn) (P n (tstar n) ^ (tstar n + 1)) W := by
  rw [win_after_steps hn le_rfl, win_after_steps hn le_rfl]
  exact winProb_le_tstar n s

end Secretary
