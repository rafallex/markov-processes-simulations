/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# The prophet inequality

A gambler sees independent rewards `X₀, X₁, …, Xₙ` one at a time and may stop once, keeping
the current reward. A prophet who sees all of them in advance gets `E[max Xᵢ]`. The
**prophet inequality** (Krengel, Sucheston and Garling, 1977) says the gambler can get at
least half of that with a single threshold, without seeing the future.

This file proves it in Mathlib's general setting: a probability space, any independent
(`iIndepFun`) integrable real random variables, measurable but otherwise arbitrary. The rule
is the threshold rule of Kleinberg and Weinberg (2012): stop at the first `Xᵢ ≥ T` with
`T = E[max Xᵢ] / 2`, and get `0` if no reward reaches `T`.

* `payoff_eq`: the rule's payoff splits as `T · 1{it stops} + Σᵢ 1{no stop before i} (Xᵢ - T)⁺`;
* `integral_payoff`: by independence, its expectation is
  `T · P(stop) + Σᵢ P(no stop before i) · E[(Xᵢ - T)⁺]`;
* `prophet_inequality`: `E[max Xᵢ] ≤ 2 E[payoff]`.

The proof: every `P(no stop before i)` is at least `1 - P(stop)`, and
`E[max Xᵢ] - T ≤ E[(max Xᵢ - T)⁺] ≤ Σᵢ E[(Xᵢ - T)⁺]`. With `T = E[max Xᵢ]/2` both parts give
at least `E[max Xᵢ]/2`. The constant `2` cannot be improved (take `X₀ = 1`, and `X₁ = 1/ε`
with probability `ε`, else `0`); that example is not formalized here.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Secretary.Prophet

variable {Ω : Type*}

/-- `1` when none of `X₀, …, X_{i-1}` reached the threshold `T`, else `0`. -/
noncomputable def below (X : ℕ → Ω → ℝ) (T : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  if ∀ j < i, X j ω < T then 1 else 0

/-- The payoff of the threshold rule on `X₀, …, Xₙ`: term `i` is `Xᵢ` exactly when `i` is the
first index with `Xᵢ ≥ T`, so the sum is the reward at the stopping time, or `0` if the rule
never stops. -/
noncomputable def payoff (X : ℕ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range (n + 1), below X T i ω * (if T ≤ X i ω then X i ω else 0)

/-- What the prophet gets: the largest of `X₀, …, Xₙ`. -/
noncomputable def prophet (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (range (n + 1)).sup' nonempty_range_add_one fun k ↦ X k ω

variable {X : ℕ → Ω → ℝ} {T : ℝ} {n : ℕ}

/-! ### Pointwise facts -/

lemma below_succ (m : ℕ) (ω : Ω) :
    below X T (m + 1) ω = if X m ω < T then below X T m ω else 0 := by
  have key : (∀ j < m + 1, X j ω < T) ↔ (∀ j < m, X j ω < T) ∧ X m ω < T :=
    ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega), h m (by omega)⟩,
      fun ⟨h, h'⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h j) (fun e ↦ e ▸ h')⟩
  unfold below
  by_cases hA : ∀ j < m, X j ω < T
  · by_cases hB : X m ω < T
    · rw [ite_eq_left (key.mpr ⟨hA, hB⟩), ite_eq_left hB, ite_eq_left hA]
    · rw [ite_eq_right fun h ↦ hB (key.mp h).2, ite_eq_right hB]
  · rw [ite_eq_right fun h ↦ hA (key.mp h).1, ite_eq_right hA, ite_self]

lemma below_nonneg (i : ℕ) (ω : Ω) : 0 ≤ below X T i ω := by
  unfold below; split_ifs <;> norm_num

lemma below_le_one (i : ℕ) (ω : Ω) : below X T i ω ≤ 1 := by
  unfold below; split_ifs <;> norm_num

lemma below_anti {i m : ℕ} (him : i ≤ m) (ω : Ω) : below X T m ω ≤ below X T i ω := by
  unfold below
  by_cases h1 : ∀ j < m, X j ω < T
  · rw [ite_eq_left h1, ite_eq_left fun j hj ↦ h1 j (by omega)]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

/-- The payoff splits into `T` times "the rule stops" and the excesses `(Xᵢ - T)⁺` over the
indices the rule reaches. -/
lemma payoff_eq (m : ℕ) (ω : Ω) :
    ∑ i ∈ range m, below X T i ω * (if T ≤ X i ω then X i ω else 0) =
      T * (1 - below X T m ω) + ∑ i ∈ range m, below X T i ω * max (X i ω - T) 0 := by
  induction m with
  | zero => simp [below]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, ih, below_succ]
    by_cases h : X m ω < T
    · rw [ite_eq_right (not_le.mpr h), ite_eq_left h, max_eq_right (by linarith)]
      ring
    · have h' : T ≤ X m ω := not_lt.mp h
      rw [ite_eq_left h', ite_eq_right h, max_eq_left (by linarith)]
      ring

lemma prophet_sub_le (ω : Ω) :
    max (prophet X n ω - T) 0 ≤ ∑ i ∈ range (n + 1), max (X i ω - T) 0 := by
  obtain ⟨k, hk, hkeq⟩ :=
    exists_mem_eq_sup' (H := nonempty_range_add_one) (f := fun k ↦ X k ω)
  unfold prophet
  rw [hkeq]
  exact single_le_sum (f := fun i ↦ max (X i ω - T) 0) (fun i _ ↦ le_max_right _ _) hk

lemma abs_prophet_le (ω : Ω) : |prophet X n ω| ≤ ∑ i ∈ range (n + 1), |X i ω| := by
  obtain ⟨k, hk, hkeq⟩ :=
    exists_mem_eq_sup' (H := nonempty_range_add_one) (f := fun k ↦ X k ω)
  unfold prophet
  rw [hkeq]
  exact single_le_sum (f := fun i ↦ |X i ω|) (fun i _ ↦ abs_nonneg _) hk

/-! ### Measurability and integrability -/

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_below (hX : ∀ i, Measurable (X i)) (i : ℕ) : Measurable (below X T i) := by
  change Measurable fun ω ↦ if ∀ j < i, X j ω < T then (1 : ℝ) else 0
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (hX j) measurable_const

variable [IsProbabilityMeasure μ]

lemma integrable_below (hX : ∀ i, Measurable (X i)) (i : ℕ) : Integrable (below X T i) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_below hX i).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (below_nonneg i ω)]
      exact below_le_one i ω)

lemma integrable_excess (hint : ∀ i, Integrable (X i) μ) (i : ℕ) :
    Integrable (fun ω ↦ max (X i ω - T) 0) μ :=
  ((hint i).sub (integrable_const T)).pos_part

omit [IsProbabilityMeasure μ] in
lemma integrable_prophet (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ) :
    Integrable (prophet X n) μ :=
  (integrable_finsetSum _ fun i _ ↦ (hint i).abs).mono'
    (Finset.measurable_range_sup'' fun k _ ↦ hX k).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_prophet_le ω)

/-! ### Independence -/

omit [IsProbabilityMeasure μ] in
/-- Whether the rule has stopped before `i` depends only on `X₀, …, X_{i-1}`, so it is
independent of `Xᵢ`. -/
lemma indepFun_below_excess (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (i : ℕ) :
    IndepFun (below X T i) (fun ω ↦ max (X i ω - T) 0) μ := by
  have h := hind.indepFun_finset (range i) {i} (by simp) hX
  have hφ : Measurable fun y : range i → ℝ ↦ if ∀ j, y j < T then (1 : ℝ) else 0 := by
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt (measurable_pi_apply j) measurable_const
  have hψ : Measurable fun y : ({i} : Finset ℕ) → ℝ ↦ max (y ⟨i, mem_singleton_self i⟩ - T) 0 :=
    by fun_prop
  convert h.comp hφ hψ using 1
  · funext ω
    simp only [Function.comp_apply, below]
    by_cases hA : ∀ j < i, X j ω < T
    · rw [ite_eq_left hA, ite_eq_left fun j : range i ↦ hA j (mem_range.mp j.property)]
    · rw [ite_eq_right hA, ite_eq_right fun h : ∀ j : range i, X j ω < T ↦
        hA fun j hj ↦ h ⟨j, mem_range.mpr hj⟩]
  · rfl

theorem integral_mul_below (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hind : iIndepFun X μ) (i : ℕ) :
    ∫ ω, below X T i ω * max (X i ω - T) 0 ∂μ =
      (∫ ω, below X T i ω ∂μ) * ∫ ω, max (X i ω - T) 0 ∂μ :=
  (indepFun_below_excess hX hind i).integral_fun_mul_eq_mul_integral
    (integrable_below hX i).aestronglyMeasurable (integrable_excess hint i).aestronglyMeasurable

/-- **The expected payoff of a threshold rule**: `T · P(stop) + Σᵢ P(no stop before i) ·
E[(Xᵢ - T)⁺]`. -/
theorem integral_payoff (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hind : iIndepFun X μ) :
    ∫ ω, payoff X T n ω ∂μ = T * (1 - ∫ ω, below X T (n + 1) ω ∂μ) +
      ∑ i ∈ range (n + 1), (∫ ω, below X T i ω ∂μ) * ∫ ω, max (X i ω - T) 0 ∂μ := by
  have hbg : ∀ i ∈ range (n + 1),
      Integrable (fun ω ↦ below X T i ω * max (X i ω - T) 0) μ := fun i _ ↦
    ((integrable_excess (T := T) hint i).indicator
      (s := {ω | ∀ j < i, X j ω < T}) (by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (hX j) measurable_const)).congr
      (ae_of_all _ fun ω ↦ by
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, below]
        split_ifs <;> simp)
  have hpay : payoff X T n = fun ω ↦ T * (1 - below X T (n + 1) ω) +
      ∑ i ∈ range (n + 1), below X T i ω * max (X i ω - T) 0 :=
    funext fun ω ↦ payoff_eq (n + 1) ω
  rw [hpay, integral_add, integral_const_mul, integral_sub, integral_finsetSum _ hbg]
  · congr 1
    · simp
    · exact sum_congr rfl fun i _ ↦ integral_mul_below hX hint hind i
  · exact integrable_const 1
  · exact integrable_below hX _
  · exact ((integrable_const 1).sub (integrable_below hX _)).const_mul T
  · exact integrable_finsetSum _ hbg

/-! ### The prophet inequality -/

/-- **The prophet inequality.** For independent integrable rewards `X₀, …, Xₙ`, stopping at the
first `Xᵢ ≥ E[max Xⱼ] / 2` earns at least half of what a prophet earns. -/
theorem prophet_inequality (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hind : iIndepFun X μ) :
    ∫ ω, prophet X n ω ∂μ ≤ 2 * ∫ ω, payoff X ((∫ ω, prophet X n ω ∂μ) / 2) n ω ∂μ := by
  set E := ∫ ω, prophet X n ω ∂μ with hE
  rw [integral_payoff hX hint hind]
  set β := ∫ ω, below X (E / 2) (n + 1) ω ∂μ with hβ
  have hP := integrable_prophet (n := n) hX hint (μ := μ)
  have hβ0 : 0 ≤ β := integral_nonneg fun ω ↦ below_nonneg _ ω
  have hc : ∀ i, 0 ≤ ∫ ω, max (X i ω - E / 2) 0 ∂μ :=
    fun i ↦ integral_nonneg fun ω ↦ le_max_right _ _
  have h1 : β * ∑ i ∈ range (n + 1), ∫ ω, max (X i ω - E / 2) 0 ∂μ ≤
      ∑ i ∈ range (n + 1), (∫ ω, below X (E / 2) i ω ∂μ) * ∫ ω, max (X i ω - E / 2) 0 ∂μ := by
    rw [mul_sum]
    refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ (hc i)
    exact integral_mono (integrable_below hX _) (integrable_below hX _)
      fun ω ↦ below_anti (by have := mem_range.mp hi; omega) ω
  have h2 : E - E / 2 ≤ ∑ i ∈ range (n + 1), ∫ ω, max (X i ω - E / 2) 0 ∂μ :=
    calc E - E / 2 = ∫ ω, (prophet X n ω - E / 2) ∂μ := by
          rw [integral_sub hP (integrable_const _), ← hE]
          simp
      _ ≤ ∫ ω, max (prophet X n ω - E / 2) 0 ∂μ :=
          integral_mono (hP.sub (integrable_const _)) (hP.sub (integrable_const _)).pos_part
            fun ω ↦ le_max_left _ _
      _ ≤ ∫ ω, ∑ i ∈ range (n + 1), max (X i ω - E / 2) 0 ∂μ :=
          integral_mono (hP.sub (integrable_const _)).pos_part
            (integrable_finsetSum _ fun i _ ↦ integrable_excess hint i)
            fun ω ↦ prophet_sub_le ω
      _ = _ := integral_finsetSum _ fun i _ ↦ integrable_excess hint i
  have h3 := mul_le_mul_of_nonneg_left h2 hβ0
  nlinarith

end Secretary.Prophet
