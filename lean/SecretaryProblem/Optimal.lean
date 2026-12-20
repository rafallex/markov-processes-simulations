/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Basic

/-!
# Theorem 3.1: the optimal strategy

The report defines, for a candidate seen at time `t`,

* `f(t) = t/n`, the probability of winning if we accept it,
* `g(t) = ∑_{t' > t} p_{t,t'} v(t')`, the probability of winning if we reject it and
  continue optimally,
* `v(t) = max (f(t), g(t))`, the probability of winning under the optimal strategy.

Here `v` is defined by exactly this backward recursion (`v`), and Theorem 3.1 is
proved by backward induction: accepting the candidate at time `t` is optimal exactly
when `1/t + 1/(t+1) + ⋯ + 1/(n-1) ≤ 1`, and `t* + 1` is the smallest such `t`.

We also prove that this is optimal against every rule that accepts or rejects a candidate
according to its time alone, that is, the chain's current state (`u_le_v`); `Stopping.lean`
extends this to rules that use all the relative ranks seen so far. Finally we compute the
success probability of every threshold rule in closed form (`winProb_eq`). This is the solid
"Markov chain solution" curve in Figure 1; the dashed "Analytical solution" curve there is
the approximation `(s/n) log(n/s)`.
-/

open Finset

namespace Secretary

/-- `v n t`: the probability of winning from a candidate at time `t` under the optimal
strategy, defined by the report's recursion `v(t) = max (f(t), ∑_{t'>t} p_{t,t'} v(t'))`. -/
noncomputable def v (n t : ℕ) : ℝ :=
  max (f n t) (∑ x ∈ (Ioc t n).attach, p t x * v n x)
termination_by n - t
decreasing_by
  have := mem_Ioc.mp x.property
  omega

/-- `g n t`: the probability of winning if we reject the candidate at time `t` and then
follow the optimal strategy. -/
noncomputable def g (n t : ℕ) : ℝ := ∑ t' ∈ Ioc t n, p t t' * v n t'

lemma v_eq (n t : ℕ) : v n t = max (f n t) (g n t) := by
  rw [v, g, sum_attach (Ioc t n) (fun x => p t x * v n x)]

lemma f_le_v (n t : ℕ) : f n t ≤ v n t := by
  rw [v_eq]; exact le_max_left _ _

lemma g_le_v (n t : ℕ) : g n t ≤ v n t := by
  rw [v_eq]; exact le_max_right _ _

/-! ### The threshold `t*` -/

lemma exists_H_le_one (n : ℕ) : ∃ t, 1 ≤ t ∧ H n t ≤ 1 :=
  ⟨n + 1, by omega, by simp [H]⟩

/-- `tau n = t* + 1`: the smallest `t ≥ 1` with `1/t + ⋯ + 1/(n-1) ≤ 1`. -/
noncomputable def tau (n : ℕ) : ℕ := Nat.find (exists_H_le_one n)

/-- `t*`, the length of the observation phase. -/
noncomputable def tstar (n : ℕ) : ℕ := tau n - 1

lemma one_le_tau (n : ℕ) : 1 ≤ tau n := (Nat.find_spec (exists_H_le_one n)).1

lemma H_tau_le_one (n : ℕ) : H n (tau n) ≤ 1 := (Nat.find_spec (exists_H_le_one n)).2

lemma tau_eq_tstar_add_one (n : ℕ) : tau n = tstar n + 1 := by
  have := one_le_tau n; unfold tstar; omega

lemma tau_le {n : ℕ} (hn : 1 ≤ n) : tau n ≤ n :=
  Nat.find_min' _ ⟨hn, by simp⟩

lemma tstar_lt {n : ℕ} (hn : 1 ≤ n) : tstar n < n := by
  have := tau_le hn; have := one_le_tau n; unfold tstar; omega

lemma H_le_one_of_tau_le {n t : ℕ} (ht : tau n ≤ t) : H n t ≤ 1 :=
  (H_antitone n ht).trans (H_tau_le_one n)

lemma one_lt_H_of_lt_tau {n t : ℕ} (h1 : 1 ≤ t) (ht : t < tau n) : 1 < H n t := by
  have := Nat.find_min (exists_H_le_one n) ht
  push Not at this
  exact this h1

/-- For `t ≥ 1`, the condition of Theorem 3.1 holds exactly from `t* + 1` on. -/
lemma H_le_one_iff {n t : ℕ} (h1 : 1 ≤ t) : H n t ≤ 1 ↔ tstar n < t := by
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← tau_eq_tstar_add_one]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact absurd h (not_le.mpr (one_lt_H_of_lt_tau h1 hlt))
  · exact H_le_one_of_tau_le

/-- `t* + 1` is the smallest integer `t ≥ 1` with `1/t + ⋯ + 1/(n-1) ≤ 1`, as in the
statement of Theorem 3.1. -/
theorem tstar_spec (n : ℕ) :
    H n (tstar n + 1) ≤ 1 ∧ ∀ t, 1 ≤ t → t ≤ tstar n → 1 < H n t := by
  refine ⟨?_, fun t h1 ht => ?_⟩
  · rw [← tau_eq_tstar_add_one]; exact H_tau_le_one n
  · exact one_lt_H_of_lt_tau h1 (by rw [tau_eq_tstar_add_one]; omega)

lemma lt_of_one_lt_H {n t : ℕ} (h : 1 < H n t) : t < n := by
  by_contra hle
  push Not at hle
  have : H n t = 0 := by simp [H, Ico_eq_empty_of_le hle]
  linarith

/-! ### Backward induction -/

/-- In the selection phase (`t > t*`) the best thing to do is to accept: `v(t) = f(t)`. -/
theorem v_eq_f_of_tstar_lt {n : ℕ} : ∀ t, tstar n < t → v n t = f n t := by
  intro t
  induction h : n - t using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    intro ht
    have hτ : tau n ≤ t := by rw [tau_eq_tstar_add_one]; omega
    rw [v_eq]
    apply max_eq_left
    have hg : g n t = ∑ t' ∈ Ioc t n, p t t' * f n t' := by
      apply sum_congr rfl
      intro t' ht'
      have := mem_Ioc.mp ht'
      rw [ih (n - t') (by omega) t' rfl (by omega)]
    rw [hg]
    rcases le_or_gt t n with htn | htn
    · rw [sum_p_mul_f_self htn (le_trans (one_le_tau n) hτ)]
      exact mul_le_of_le_one_right (f_nonneg n t) (H_le_one_of_tau_le hτ)
    · rw [Ioc_eq_empty (by omega)]
      simpa using f_nonneg n t

/-- In the observation phase (`1 ≤ t ≤ t*`) rejecting is strictly better: `f(t) < g(t)`. -/
theorem f_lt_g_of_le_tstar {n t : ℕ} (h1 : 1 ≤ t) (ht : t ≤ tstar n) : f n t < g n t := by
  have hH : 1 < H n t := (tstar_spec n).2 t h1 ht
  have htn : t < n := lt_of_one_lt_H hH
  have hge : ∑ t' ∈ Ioc t n, p t t' * f n t' ≤ g n t := by
    apply sum_le_sum
    intro t' ht'
    have := mem_Ioc.mp ht'
    exact mul_le_mul_of_nonneg_left (f_le_v n t') (p_nonneg (by omega))
  rw [sum_p_mul_f_self htn.le h1] at hge
  have hf : 0 < f n t := f_pos h1 (by omega)
  calc f n t < f n t * H n t := lt_mul_of_one_lt_right hf hH
    _ ≤ g n t := hge

lemma v_eq_g_of_le_tstar {n t : ℕ} (h1 : 1 ≤ t) (ht : t ≤ tstar n) : v n t = g n t := by
  rw [v_eq]; exact max_eq_right (f_lt_g_of_le_tstar h1 ht).le

/-- **Theorem 3.1 (optimal strategy).** For a candidate at time `t ≥ 1`, accepting it is
optimal (`v(t) = f(t)`) exactly when `t > t*`, and for `t ≤ t*` rejecting it is strictly
better. Together with `tstar_spec`, `t* + 1` is the smallest integer `t` with
`1/(n-1) + 1/(n-2) + ⋯ + 1/t ≤ 1`. -/
theorem optimal_strategy {n t : ℕ} (h1 : 1 ≤ t) :
    (v n t = f n t ↔ tstar n < t) ∧ (t ≤ tstar n → f n t < v n t) := by
  have hlt : t ≤ tstar n → f n t < v n t := fun ht =>
    (f_lt_g_of_le_tstar h1 ht).trans_le (g_le_v n t)
  refine ⟨⟨fun h => ?_, v_eq_f_of_tstar_lt t⟩, hlt⟩
  by_contra hle
  push Not at hle
  exact absurd h (hlt hle).ne'

/-- The report's first steps of the backward induction: `v(n) = f(n)`. -/
lemma v_self {n : ℕ} (hn : 1 ≤ n) : v n n = f n n :=
  v_eq_f_of_tstar_lt n (tstar_lt hn)

/-- … and `v(n - 1) = f(n - 1)` for `n ≥ 2` (the report states it for `n ≥ 3`). -/
lemma v_pred {n : ℕ} (hn : 2 ≤ n) : v n (n - 1) = f n (n - 1) := by
  apply v_eq_f_of_tstar_lt
  rw [← H_le_one_iff (by omega)]
  have : H n (n - 1) = 1 / ((n - 1 : ℕ) : ℝ) := by
    rw [H_eq_add (by omega), show n - 1 + 1 = n by omega, H_self, add_zero]
  rw [this]
  have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  rw [div_le_one (by linarith)]
  exact this

/-! ### Every other rule based on the current state does at most as well -/

/-- The probability of winning, starting from a candidate at time `t`, with the rule
"accept a candidate at time `t'` if and only if `stop t' = true`". -/
noncomputable def u (stop : ℕ → Bool) (n t : ℕ) : ℝ :=
  if stop t then f n t else ∑ x ∈ (Ioc t n).attach, p t x * u stop n x
termination_by n - t
decreasing_by
  have := mem_Ioc.mp x.property
  omega

lemma u_eq (stop : ℕ → Bool) (n t : ℕ) :
    u stop n t = if stop t then f n t else ∑ t' ∈ Ioc t n, p t t' * u stop n t' := by
  rw [u, sum_attach (Ioc t n) (fun x => p t x * u stop n x)]

/-- No rule that accepts or rejects a candidate according to its time alone beats the optimal
value: `u stop n t ≤ v n t` for every `stop : ℕ → Bool`. -/
theorem u_le_v (stop : ℕ → Bool) (n : ℕ) : ∀ t, u stop n t ≤ v n t := by
  intro t
  induction h : n - t using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    rw [u_eq]
    split
    · exact f_le_v n t
    · refine le_trans ?_ (g_le_v n t)
      apply sum_le_sum
      intro t' ht'
      have := mem_Ioc.mp ht'
      exact mul_le_mul_of_nonneg_left (ih (n - t') (by omega) t' rfl) (p_nonneg (by omega))

/-- The threshold rule "reject the first `s` items, then accept the first candidate". -/
def threshold (s : ℕ) : ℕ → Bool := fun t => decide (s < t)

/-- The threshold rule with `s = t*` attains the optimal value from every time `t ≥ 1`. -/
theorem u_threshold_tstar {n : ℕ} : ∀ t, 1 ≤ t → u (threshold (tstar n)) n t = v n t := by
  intro t
  induction h : n - t using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    intro h1
    rw [u_eq]
    by_cases hst : tstar n < t
    · simp [threshold, hst, v_eq_f_of_tstar_lt t hst]
    · have hle : t ≤ tstar n := by omega
      simp only [threshold, hst, decide_false, Bool.false_eq_true, ite_false]
      rw [v_eq_g_of_le_tstar h1 hle, g]
      apply sum_congr rfl
      intro t' ht'
      have := mem_Ioc.mp ht'
      rw [ih (n - t') (by omega) t' rfl (by omega)]

/-- **Optimality.** Among all rules that accept or reject a candidate according to its time
alone (the chain's current state), the threshold rule with `s = t*` has the highest
probability of winning. -/
theorem threshold_tstar_optimal (stop : ℕ → Bool) (n : ℕ) :
    u stop n 1 ≤ u (threshold (tstar n)) n 1 := by
  rw [u_threshold_tstar 1 le_rfl]
  exact u_le_v stop n 1

/-! ### The success probability of every threshold rule (Figure 1) -/

/-- The probability of picking the best item when we reject the first `s` items and then
accept the first candidate. -/
noncomputable def winProb (n s : ℕ) : ℝ := u (threshold s) n 1

lemma u_threshold_sel {n s t : ℕ} (hst : s < t) : u (threshold s) n t = f n t := by
  rw [u_eq]; simp [threshold, hst]

/-- During the observation phase the winning probability of the threshold rule does not
depend on the current time: it is `(s/n) H n s` for every `1 ≤ t ≤ s`. -/
lemma u_threshold_obs {n s : ℕ} (hsn : s ≤ n) :
    ∀ t, 1 ≤ t → t ≤ s → u (threshold s) n t = (s : ℝ) / n * H n s := by
  intro t
  induction h : s - t using Nat.strong_induction_on generalizing t with
  | _ k ih =>
    intro h1 hts
    have hs1 : 1 ≤ s := le_trans h1 hts
    rw [u_eq]
    simp only [threshold, show ¬ s < t by omega, decide_false, Bool.false_eq_true, ite_false]
    rw [← sum_Ioc_consecutive _ hts hsn]
    have hobs : ∑ t' ∈ Ioc t s, p t t' * u (threshold s) n t'
        = (∑ t' ∈ Ioc t s, p t t') * ((s : ℝ) / n * H n s) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t' ht'
      have := mem_Ioc.mp ht'
      rw [ih (s - t') (by omega) t' rfl (by omega) this.2]
    have hsel : ∑ t' ∈ Ioc s n, p t t' * u (threshold s) n t'
        = ∑ t' ∈ Ioc s n, p t t' * f n t' := by
      apply sum_congr rfl
      intro t' ht'
      rw [u_threshold_sel (mem_Ioc.mp ht').1]
    rw [hobs, hsel, sum_p h1 hts, sum_p_mul_f hsn hs1]
    have : (s : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      linarith
    field_simp
    ring

/-- **Closed form for Figure 1 (solid curve).** For `1 ≤ s ≤ n`, rejecting the first `s`
items and then accepting the first candidate wins with probability
`(s/n) (1/s + ⋯ + 1/(n-1))`; with `s = 0` we accept the first item and win with
probability `1/n`. -/
theorem winProb_eq {n s : ℕ} (hsn : s ≤ n) :
    winProb n s = if s = 0 then (1 : ℝ) / n else (s : ℝ) / n * H n s := by
  unfold winProb
  split_ifs with hs
  · subst hs; rw [u_threshold_sel (by norm_num), f]; simp
  · exact u_threshold_obs hsn 1 le_rfl (by omega)

/-- The optimal probability of winning, `v n 1`, is the success probability of the
threshold rule with `s = t*`. -/
theorem v_one_eq {n : ℕ} (hn : 1 ≤ n) :
    v n 1 = if tstar n = 0 then (1 : ℝ) / n else (tstar n : ℝ) / n * H n (tstar n) := by
  rw [← u_threshold_tstar 1 le_rfl]
  exact winProb_eq (tstar_lt hn).le

/-- No threshold beats `t*`: the curve in Figure 1 is maximised at `s = t*`. -/
theorem winProb_le_tstar (n s : ℕ) : winProb n s ≤ winProb n (tstar n) :=
  threshold_tstar_optimal (threshold s) n

end Secretary
