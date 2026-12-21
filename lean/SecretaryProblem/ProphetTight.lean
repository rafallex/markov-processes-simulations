/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Prophet

/-!
# The constant 2 in the prophet inequality is optimal

Take two rewards: `X₀ = 1`, and `X₁ = 1/ε` with probability `ε`, else `0`. A prophet gets
`E[max(X₀, X₁)] = ε · (1/ε) + (1 - ε) · 1 = 2 - ε`. A gambler decides at step 0, on an event
`D` that cannot see `X₁` (it is independent of `X₁`), whether to keep `X₀`; otherwise they take
`X₁`. Both choices are worth `1` on average, so every rule earns exactly `1`
(`tight_rule`). As `ε → 0` the ratio tends to `1/2`.

* `iIndepFun_of_const`: a family in which every variable but one is constant is independent;
* `integral_twoStep`: a two-step rule whose decision is independent of `X₁` earns
  `P(D) · 1 + (1 - P(D)) · E[X₁]` when `X₀ = 1`;
* `prophet_constant_optimal`: for every `c > 1/2` there are independent integrable rewards for
  which no such rule earns `c · E[max]`. So `2` cannot be lowered in `prophet_inequality`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Secretary.Prophet

variable {Ω : Type*}

lemma prophet_one (X : ℕ → Ω → ℝ) (ω : Ω) : prophet X 1 ω = max (X 0 ω) (X 1 ω) := by
  unfold prophet
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have : k = 0 ∨ k = 1 := by simp only [mem_range] at hk; omega
    rcases this with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' (fun k ↦ X k ω) (by simp)) (le_sup' (fun k ↦ X k ω) (by simp))

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A family of random variables in which every variable but `X k` is constant is
independent. -/
lemma iIndepFun_of_const {X : ℕ → Ω → ℝ} (k : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i, i ≠ k → ∀ ω, X i ω = c i) : iIndepFun X μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hpre : ∀ i, i ≠ k → X i ⁻¹' sets i = if c i ∈ sets i then Set.univ else ∅ := by
    intro i hi
    ext ω
    split_ifs with h <;> simp [hc i hi ω, h]
  by_cases h : ∀ i ∈ S, i ≠ k → c i ∈ sets i
  · have hA : (⋂ i ∈ S, X i ⁻¹' sets i) = if k ∈ S then X k ⁻¹' sets k else Set.univ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      split_ifs with hk
      · refine ⟨fun H ↦ H k hk, fun H i hi ↦ ?_⟩
        by_cases hik : i = k
        · subst hik; exact H
        · rw [hc i hik ω]; exact h i hi hik
      · simp only [Set.mem_univ, iff_true]
        intro i hi
        have hik : i ≠ k := fun e ↦ hk (e ▸ hi)
        rw [hc i hik ω]
        exact h i hi hik
    have hP : ∏ i ∈ S, μ (X i ⁻¹' sets i) =
        ∏ i ∈ S, if i = k then μ (X k ⁻¹' sets k) else 1 := by
      refine prod_congr rfl fun i hi ↦ ?_
      split_ifs with hik
      · rw [hik]
      · rw [hpre i hik, ite_eq_left (h i hi hik), measure_univ]
    rw [hA, hP, prod_ite_eq']
    split_ifs <;> simp
  · simp only [not_forall] at h
    obtain ⟨i, hi, hik, hci⟩ := h
    have hempty : X i ⁻¹' sets i = ∅ := by rw [hpre i hik, ite_eq_right hci]
    rw [prod_eq_zero hi (by rw [hempty, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hi) (by rw [hempty, measure_empty])

/-- A two-step rule: keep `X₀` on the event `D`, otherwise take `X₁`. -/
noncomputable def twoStep (D : Set Ω) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  D.indicator 1 ω * X 0 ω + (1 - D.indicator 1 ω) * X 1 ω

/-- With `X₀ = 1` and a decision that cannot see `X₁`, a two-step rule earns
`P(D) + (1 - P(D)) E[X₁]`. -/
theorem integral_twoStep {X : ℕ → Ω → ℝ} {D : Set Ω} (h0 : ∀ ω, X 0 ω = 1)
    (hX1 : Integrable (X 1) μ) (hD : MeasurableSet D)
    (hind : IndepFun (D.indicator (1 : Ω → ℝ)) (X 1) μ) :
    ∫ ω, twoStep D X ω ∂μ = μ.real D + (1 - μ.real D) * ∫ ω, X 1 ω ∂μ := by
  have hd : Integrable (D.indicator (1 : Ω → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hD
  have hdm : Measurable (D.indicator (1 : Ω → ℝ)) := measurable_const.indicator hD
  have h2 : ∫ ω, (1 - D.indicator (1 : Ω → ℝ) ω) * X 1 ω ∂μ =
      (∫ ω, (1 - D.indicator (1 : Ω → ℝ) ω) ∂μ) * ∫ ω, X 1 ω ∂μ :=
    (hind.comp (φ := fun x : ℝ ↦ 1 - x) (ψ := id) (measurable_id.const_sub 1)
      measurable_id).integral_fun_mul_eq_mul_integral
      ((measurable_id.const_sub 1).comp hdm).aestronglyMeasurable hX1.aestronglyMeasurable
  have hint2 : Integrable (fun ω ↦ (1 - D.indicator (1 : Ω → ℝ) ω) * X 1 ω) μ :=
    (hX1.indicator hD.compl).congr (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ D <;> simp [h])
  unfold twoStep
  simp only [h0, mul_one]
  rw [integral_add hd hint2, h2, integral_sub (integrable_const 1) hd, integral_indicator_one hD]
  simp

/-! ### The example -/

section Example

variable {ε : ℝ}

/-- The rewards: `X₀ = 1`, `X₁ = 1/ε` on `true` and `0` on `false`, and `0` after that. -/
noncomputable def tightX (ε : ℝ) : ℕ → Bool → ℝ := fun i b ↦
  if i = 0 then 1 else if i = 1 then (if b then 1 / ε else 0) else 0

/-- The probability space: `true` has probability `ε`. -/
noncomputable abbrev tightμ (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Measure Bool :=
  bernoulliMeasure true false ⟨ε, h0, h1⟩

lemma integral_tight {h0 : 0 ≤ ε} {h1 : ε ≤ 1} (f : Bool → ℝ) :
    ∫ b, f b ∂tightμ ε h0 h1 = ε * f true + (1 - ε) * f false := by
  rw [integral_bernoulliMeasure]
  rfl

lemma tight_indep {h0 : 0 ≤ ε} {h1 : ε ≤ 1} : iIndepFun (tightX ε) (tightμ ε h0 h1) :=
  iIndepFun_of_const 1 (fun i ↦ if i = 0 then 1 else 0) fun i hi b ↦ by simp [tightX, hi]

/-- The prophet gets `2 - ε`. -/
lemma integral_prophet_tight (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∫ b, prophet (tightX ε) 1 b ∂tightμ ε h0.le h1 = 2 - ε := by
  rw [integral_tight, prophet_one, prophet_one]
  have ht : max (tightX ε 0 true) (tightX ε 1 true) = 1 / ε := by
    have : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
    exact max_eq_right this
  have hf : max (tightX ε 0 false) (tightX ε 1 false) = 1 :=
    max_eq_left (show (0 : ℝ) ≤ 1 by norm_num)
  rw [ht, hf]
  field_simp
  ring

/-- Every rule that decides without seeing `X₁` earns exactly `1`. -/
theorem tight_rule (h0 : 0 < ε) (h1 : ε ≤ 1) (D : Set Bool)
    (hind : IndepFun (D.indicator (1 : Bool → ℝ)) (tightX ε 1) (tightμ ε h0.le h1)) :
    ∫ b, twoStep D (tightX ε) b ∂tightμ ε h0.le h1 = 1 := by
  rw [integral_twoStep (fun _ ↦ rfl) (integrable_bernoulliMeasure _ _ _ _)
    (MeasurableSet.of_discrete) hind, integral_tight (h0 := h0.le) (h1 := h1)]
  have ht : tightX ε 1 true = 1 / ε := rfl
  have hf : tightX ε 1 false = 0 := rfl
  have hε : ε * (1 / ε) = 1 := by field_simp
  rw [ht, hf, hε]
  ring

end Example

/-- **The constant 2 is optimal.** For every `c > 1/2` there are independent integrable
rewards for which no rule that decides without seeing the future earns `c · E[max]`. -/
theorem prophet_constant_optimal {c : ℝ} (hc : 1 / 2 < c) :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (X : ℕ → Bool → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ i, Integrable (X i) μ) ∧ iIndepFun X μ ∧
      ∀ D : Set Bool, IndepFun (D.indicator (1 : Bool → ℝ)) (X 1) μ →
        ∫ b, twoStep D X b ∂μ < c * ∫ b, prophet X 1 b ∂μ := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 / c < 2 := (div_lt_iff₀ hc0).mpr (by linarith)
  obtain ⟨ε, he0, he1, heδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε < 2 - 1 / c :=
    ⟨min (1 / 2) ((2 - 1 / c) / 2), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans (by norm_num), (min_le_right _ _).trans_lt (by linarith)⟩
  refine ⟨tightμ ε he0.le he1, inferInstance, tightX ε, fun _ ↦ .of_discrete,
    fun _ ↦ integrable_bernoulliMeasure _ _ _ _, tight_indep, fun D hD ↦ ?_⟩
  rw [tight_rule he0 he1 D hD, integral_prophet_tight he0 he1]
  have h : 1 / c < 2 - ε := by linarith
  rw [div_lt_iff₀ hc0] at h
  linarith

end Secretary.Prophet
