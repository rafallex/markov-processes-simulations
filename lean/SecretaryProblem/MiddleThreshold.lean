/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# The best single threshold for picking the top score

This file answers MathOverflow question 275026. Draw `m` independent samples from the law on
`[0, 1]` with `P(X ≤ a) = a ^ 2`, give `x` the score `(x - 1/2) ^ 2`, and take the first sample
whose score is at least `θ`. Which `θ` makes it most likely that the sample taken has the largest
score of all?

* `best_threshold`: for `m ≥ 2` there is exactly one best threshold, `θ = p ^ 2 / 4`, where `p` is
  the only number in `(0, 1)` with
  `∑_{j=1}^m (m - j) / j * p ^ (-j) = m * (1 + 1/2 + ... + 1/m)`.
* `winProb_eq_F`: the chance of success at `θ ≤ 1/4` is `∑_{j=1}^m (q ^ (m - j) - q ^ m) / j`,
  where `q = 2 √θ`.
* `two_samples`: for `m = 2` the best threshold is `1/36`, with chance `2/3`.

The idea: `|2 X - 1|` is uniform on `[0, 1]` (`measurePreserving_abs`) and the score is an
increasing function of it, so only `q = P(score ≤ θ) = 2 √θ` matters. Conditioning on the first
sample gives a recursion in `m` (`uprob_succ`), and the derivative of its solution changes sign
exactly once.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Secretary.MiddleThreshold

/-- The law on `[0, 1]` with `P(X ≤ a) = a ^ 2`, given by its density `2 x`; see `law_Iic`. -/
noncomputable def law : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity fun x ↦ ENNReal.ofReal (2 * x)

/-- The score of a sample. -/
noncomputable def score (x : ℝ) : ℝ := (x - 1 / 2) ^ 2

/-- The rule with threshold `θ` succeeds: there is a first sample with score at least `θ`, and no
sample has a larger score. -/
def Wins {m : ℕ} (θ : ℝ) (x : Fin m → ℝ) : Prop :=
  ∃ i, θ ≤ score (x i) ∧ (∀ j < i, score (x j) < θ) ∧ ∀ j, score (x j) ≤ score (x i)

/-- The chance that the rule with threshold `θ` succeeds on `m` independent samples. -/
noncomputable def winProb (m : ℕ) (θ : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin m ↦ law).real {x | Wins θ x}

/-! ### The law of the scores -/

lemma lintegral_two_mul {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) :
    ∫⁻ x in Icc c d, ENNReal.ofReal (2 * x) = ENNReal.ofReal (d ^ 2 - c ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  · exact (by fun_prop : Continuous fun x : ℝ ↦ 2 * x).integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx ↦ ?_)
    exact mul_nonneg zero_le_two (hc.trans hx.1)

/-- The law is the one in the question. -/
theorem law_Iic {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : law (Iic a) = ENNReal.ofReal (a ^ 2) := by
  have e : Iic a ∩ Icc 0 1 = Icc 0 a := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h1⟩⟩
  rw [law, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, e,
    lintegral_two_mul le_rfl h0]
  simp

instance : IsProbabilityMeasure law := ⟨by
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_two_mul le_rfl zero_le_one]
  simp⟩

/-- The uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

lemma unif_Iic {a : ℝ} (h1 : a ≤ 1) : unif (Iic a) = ENNReal.ofReal a := by
  have e : Iic a ∩ Icc 0 1 = Icc 0 a := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans h1⟩⟩
  rw [unif, Measure.restrict_apply measurableSet_Iic, e, Real.volume_Icc, sub_zero]

lemma unif_Iio {a : ℝ} (h1 : a ≤ 1) : unif (Iio a) = ENNReal.ofReal a := by
  have e : Iio a ∩ Icc 0 1 = Ico 0 a := by
    ext x
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.le.trans h1⟩⟩
  rw [unif, Measure.restrict_apply measurableSet_Iio, e, Real.volume_Ico, sub_zero]

lemma unif_restrict_Ici {p : ℝ} (h0 : 0 ≤ p) :
    unif.restrict (Ici p) = volume.restrict (Icc p 1) := by
  have e : Ici p ∩ Icc 0 1 = Icc p 1 := by
    ext x
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h0.trans h.1, h.2⟩⟩
  rw [unif, Measure.restrict_restrict measurableSet_Ici, e]

/-- `|2 X - 1|` is uniform on `[0, 1]`. -/
lemma measurePreserving_abs : MeasurePreserving (fun x : ℝ ↦ |2 * x - 1|) law unif := by
  have hm : Measurable fun x : ℝ ↦ |2 * x - 1| := by fun_prop
  refine ⟨hm, Measure.ext_of_Iic _ _ fun a ↦ ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, law, withDensity_apply _ (hm measurableSet_Iic),
    Measure.restrict_restrict (hm measurableSet_Iic)]
  rcases lt_or_ge a 0 with ha | ha
  · have e : (fun x : ℝ ↦ |2 * x - 1|) ⁻¹' Iic a ∩ Icc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_and]
      intro h
      linarith [abs_nonneg (2 * x - 1)]
    rw [e, unif_Iic (by linarith), ENNReal.ofReal_of_nonpos ha.le]
    simp
  rcases le_total a 1 with h1 | h1
  · have e : (fun x : ℝ ↦ |2 * x - 1|) ⁻¹' Iic a ∩ Icc 0 1 = Icc ((1 - a) / 2) ((1 + a) / 2) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, abs_le]
      constructor
      · rintro ⟨⟨h2, h3⟩, -⟩
        constructor <;> linarith
      · rintro ⟨h2, h3⟩
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [e, lintegral_two_mul (by linarith) (by linarith), unif_Iic h1]
    congr 1; ring
  · have e : (fun x : ℝ ↦ |2 * x - 1|) ⁻¹' Iic a ∩ Icc 0 1 = Icc 0 1 := by
      refine inter_eq_right.mpr fun x hx ↦ ?_
      simp only [mem_preimage, mem_Iic, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have e' : unif (Iic a) = 1 := by
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = unif (Iic 1) := by rw [unif_Iic le_rfl, ENNReal.ofReal_one]
        _ ≤ unif (Iic a) := measure_mono (Iic_subset_Iic.mpr h1)
    rw [e, e', lintegral_two_mul le_rfl zero_le_one]
    simp

lemma score_eq (x : ℝ) : score x = (|2 * x - 1| / 2) ^ 2 := by
  rw [div_pow, sq_abs, score]; ring

lemma le_score_iff (θ x : ℝ) : θ ≤ score x ↔ 2 * √θ ≤ |2 * x - 1| := by
  rw [score_eq, ← Real.sqrt_le_left (by positivity)]
  constructor <;> intro h <;> linarith

lemma score_lt_iff (θ x : ℝ) : score x < θ ↔ |2 * x - 1| < 2 * √θ := by
  rw [← not_le, le_score_iff, not_le]

lemma score_le_iff (x y : ℝ) : score x ≤ score y ↔ |2 * x - 1| ≤ |2 * y - 1| := by
  rw [score_eq, score_eq, sq_le_sq₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Uniform scores -/

/-- The same event for uniform scores `v` and the level `p`. -/
def Win {n : ℕ} (p : ℝ) (v : Fin n → ℝ) : Prop :=
  ∃ i, p ≤ v i ∧ (∀ j < i, v j < p) ∧ ∀ j, v j ≤ v i

lemma wins_iff {m : ℕ} (θ : ℝ) (x : Fin m → ℝ) :
    Wins θ x ↔ Win (2 * √θ) fun i ↦ |2 * x i - 1| := by
  exact exists_congr fun i ↦ and_congr (le_score_iff _ _)
    (and_congr (forall₂_congr fun j _ ↦ score_lt_iff _ _) (forall_congr' fun j ↦ score_le_iff _ _))

lemma measurableSet_win (n : ℕ) (p : ℝ) : MeasurableSet {v : Fin n → ℝ | Win p v} := by
  simp only [Win, ofPred_exists, ofPred_and, ofPred_forall]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_le measurable_const (measurable_pi_apply i)).inter
      ((MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (measurable_pi_apply j) measurable_const).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)))

/-- The chance of success for uniform scores. -/
noncomputable def uprob (n : ℕ) (p : ℝ) : ℝ≥0∞ :=
  Measure.pi (fun _ : Fin n ↦ unif) {v | Win p v}

lemma winProb_eq_uprob (m : ℕ) (θ : ℝ) : winProb m θ = (uprob m (2 * √θ)).toReal := by
  have e : {x : Fin m → ℝ | Wins θ x} =
      (fun (a : Fin m → ℝ) i ↦ |2 * a i - 1|) ⁻¹' {v | Win (2 * √θ) v} := by
    ext x; exact wins_iff θ x
  have h : Measure.pi (fun _ : Fin m ↦ law)
      ((fun (a : Fin m → ℝ) i ↦ |2 * a i - 1|) ⁻¹' {v | Win (2 * √θ) v}) =
        Measure.pi (fun _ : Fin m ↦ unif) {v | Win (2 * √θ) v} :=
    (measurePreserving_pi (fun _ : Fin m ↦ law) (fun _ ↦ unif)
      fun _ ↦ measurePreserving_abs).measure_preimage (measurableSet_win m _).nullMeasurableSet
  rw [winProb, measureReal_def, e, h, uprob]

lemma win_succ {n : ℕ} (p : ℝ) (x : Fin (n + 1) → ℝ) :
    Win p x ↔ x 0 < p ∧ Win p (fun j : Fin n ↦ x j.succ) ∨
      p ≤ x 0 ∧ ∀ j : Fin n, x j.succ ≤ x 0 := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    induction i using Fin.cases with
    | zero => exact Or.inr ⟨h1, fun j ↦ h3 j.succ⟩
    | succ i =>
      exact Or.inl ⟨h2 0 (Fin.succ_pos i), i, h1,
        fun j hj ↦ h2 j.succ (Fin.succ_lt_succ_iff.mpr hj), fun j ↦ h3 j.succ⟩
  · rintro (⟨h0, i, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · refine ⟨i.succ, h1, fun j hj ↦ ?_, fun j ↦ ?_⟩
      · induction j using Fin.cases with
        | zero => exact h0
        | succ j => exact h2 j (Fin.succ_lt_succ_iff.mp hj)
      · induction j using Fin.cases with
        | zero => exact (h0.trans_le h1).le
        | succ j => exact h3 j
    · refine ⟨0, h1, fun j hj ↦ absurd hj (by simp), fun j ↦ ?_⟩
      induction j using Fin.cases with
      | zero => exact le_rfl
      | succ j => exact h2 j

lemma uprob_zero (p : ℝ) : uprob 0 p = 0 := by
  have : {v : Fin 0 → ℝ | Win p v} = ∅ := by
    ext v; simp [Win]
  rw [uprob, this, measure_empty]

lemma lintegral_pow_Icc (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∫⁻ x in Icc p 1, ENNReal.ofReal (x ^ n) = ENNReal.ofReal ((1 - p ^ (n + 1)) / (n + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1, integral_pow, one_pow]
  · exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ n).integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx ↦ ?_)
    exact pow_nonneg (h0.trans hx.1) n

/-- Condition on the first sample. Below the level it is skipped and the others must succeed; above
the level it is taken and must beat the others. -/
lemma uprob_succ (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    uprob (n + 1) p =
      ENNReal.ofReal p * uprob n p + ENNReal.ofReal ((1 - p ^ (n + 1)) / (n + 1)) := by
  set S : Set (ℝ × (Fin n → ℝ)) :=
    {q | q.1 < p ∧ Win p q.2 ∨ p ≤ q.1 ∧ ∀ j, q.2 j ≤ q.1} with hS
  have hSm : MeasurableSet S := by
    have a1 : MeasurableSet {q : ℝ × (Fin n → ℝ) | q.1 < p} :=
      measurableSet_lt measurable_fst measurable_const
    have a2 : MeasurableSet {q : ℝ × (Fin n → ℝ) | Win p q.2} :=
      measurable_snd (measurableSet_win n p)
    have a3 : MeasurableSet {q : ℝ × (Fin n → ℝ) | p ≤ q.1} :=
      measurableSet_le measurable_const measurable_fst
    have a4 : MeasurableSet {q : ℝ × (Fin n → ℝ) | ∀ j, q.2 j ≤ q.1} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j ↦
        measurableSet_le ((measurable_pi_apply j).comp measurable_snd) measurable_fst
    exact (a1.inter a2).union (a3.inter a4)
  have e : {x : Fin (n + 1) → ℝ | Win p x} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 ⁻¹' S := by
    ext x
    exact win_succ p x
  have key : ∀ v, (Measure.pi fun _ : Fin n ↦ unif) (Prod.mk v ⁻¹' S) =
      if v < p then uprob n p else unif (Iic v) ^ n := by
    intro v
    split_ifs with hv
    · have : Prod.mk v ⁻¹' S = {y : Fin n → ℝ | Win p y} := by
        ext y; simp [hS, hv, not_le.mpr hv]
      rw [this, uprob]
    · have : Prod.mk v ⁻¹' S = Set.pi univ fun _ : Fin n ↦ Iic v := by
        ext y; simp [hS, hv, not_lt.mp hv, Pi.le_def]
      rw [this, Measure.pi_pi]
      simp
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ unif) 0)
  have hpre : Measure.pi (fun _ : Fin (n + 1) ↦ unif)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 ⁻¹' S) =
        (unif.prod (Measure.pi fun _ : Fin n ↦ unif)) S := hmp.measure_preimage_equiv S
  rw [uprob, e, hpre, Measure.prod_apply hSm, lintegral_congr key,
    ← lintegral_add_compl _ (measurableSet_Iio : MeasurableSet (Iio p))]
  congr 1
  · have h2 : ∫⁻ v in Iio p, (if v < p then uprob n p else unif (Iic v) ^ n) ∂unif =
        ∫⁻ _ in Iio p, uprob n p ∂unif :=
      setLIntegral_congr_fun measurableSet_Iio fun v (hv : v < p) ↦ ite_eq_left hv
    rw [h2, setLIntegral_const, unif_Iio h1, mul_comm]
  · rw [compl_Iio, unif_restrict_Ici h0, ← lintegral_pow_Icc n h0 h1]
    refine setLIntegral_congr_fun measurableSet_Icc fun v hv ↦ ?_
    simp only [ite_eq_right (not_lt.mpr hv.1)]
    rw [unif_Iic hv.2, ENNReal.ofReal_pow (h0.trans hv.1)]

lemma uprob_of_one_lt (n : ℕ) {p : ℝ} (h1 : 1 < p) : uprob n p = 0 := by
  have hsub : {v : Fin n → ℝ | Win p v} ⊆ ⋃ i, Function.eval i ⁻¹' Ici p := by
    rintro v ⟨i, hi, -⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  refine Measure.pi_eval_preimage_null _ ?_
  have e : Ici p ∩ Icc 0 1 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
    intro h _
    linarith
  rw [unif, Measure.restrict_apply measurableSet_Ici, e, measure_empty]

/-- The chance of success as a function of `p = P(score ≤ θ)`. -/
noncomputable def F (m : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (p ^ (m - 1 - j) - p ^ m) / (j + 1)

lemma F_succ (n : ℕ) (p : ℝ) : F (n + 1) p = p * F n p + (1 - p ^ (n + 1)) / (n + 1) := by
  rw [F, Finset.sum_range_succ, F, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have : n + 1 - 1 - j = n - 1 - j + 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [this, pow_succ, pow_succ]; ring
  · rw [show n + 1 - 1 - n = 0 by omega, pow_zero]

lemma uprob_eq (n : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    uprob n p = ENNReal.ofReal (F n p) ∧ 0 ≤ F n p := by
  induction n with
  | zero => simp [uprob_zero, F]
  | succ n ih =>
    have h2 : 0 ≤ (1 - p ^ (n + 1)) / ((n : ℝ) + 1) :=
      div_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by positivity)
    rw [uprob_succ n h0 h1, ih.1, F_succ, ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_add (mul_nonneg h0 ih.2) h2]
    exact ⟨rfl, add_nonneg (mul_nonneg h0 ih.2) h2⟩

lemma winProb_eq_F (m : ℕ) {θ : ℝ} (h : θ ≤ 1 / 4) : winProb m θ = F m (2 * √θ) := by
  have h1 : 2 * √θ ≤ 1 := by
    have : √θ ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num; linarith)
    linarith
  have h2 := uprob_eq m (by positivity) h1
  rw [winProb_eq_uprob, h2.1, ENNReal.toReal_ofReal h2.2]

lemma winProb_of_lt (m : ℕ) {θ : ℝ} (h : 1 / 4 < θ) : winProb m θ = 0 := by
  have h1 : 1 < 2 * √θ := by
    have : 1 / 2 < √θ := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; linarith)
    linarith
  rw [winProb_eq_uprob, uprob_of_one_lt m h1, ENNReal.toReal_zero]

/-! ### The best level -/

/-- The slope of `F` at `p` has the sign of this function at `1 / p`. -/
noncomputable def G (m : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (((m : ℝ) - 1 - j) * u ^ (j + 1) - m) / (j + 1)

lemma hasDerivAt_F (m : ℕ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (F m) (p ^ (m - 1) * G m p⁻¹) p := by
  have h : HasDerivAt (F m) (∑ j ∈ Finset.range m,
      (((m - 1 - j : ℕ) : ℝ) * p ^ (m - 1 - j - 1) - m * p ^ (m - 1)) / (j + 1)) p := by
    unfold F
    exact HasDerivAt.fun_sum fun j _ ↦
      ((hasDerivAt_pow _ p).sub (hasDerivAt_pow _ p)).div_const _
  convert h using 1
  rw [G, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + j + 1 :=
    ⟨m - 1 - j, by have := Finset.mem_range.mp hj; omega⟩
  rw [show k + j + 1 - 1 - j = k by omega, show k + j + 1 - 1 = k + j by omega]
  have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
  rcases k with _ | k
  · push_cast
    ring
  · have h3 : p ^ (k + 1 + j) * p⁻¹ ^ (j + 1) = p ^ k := by
      rw [show k + 1 + j = k + (j + 1) by ring, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hp.ne', one_pow, mul_one]
    rw [show k + 1 - 1 = k by omega]
    push_cast
    linear_combination ((k : ℝ) + 1) / (j + 1) * h3

lemma G_lt {m : ℕ} (hm : 2 ≤ m) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) : G m u < G m v := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · have h1 : (0 : ℝ) ≤ (m : ℝ) - 1 - j := by
      have : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Finset.mem_range.mp hj
      push_cast at this; linarith
    have h2 : u ^ (j + 1) ≤ v ^ (j + 1) := pow_le_pow_left₀ hu huv.le _
    have h3 := mul_le_mul_of_nonneg_left h2 h1
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h3 : ((m : ℝ) - 1) * u < ((m : ℝ) - 1) * v := mul_lt_mul_of_pos_left huv (by linarith)
    simp only [Nat.cast_zero, zero_add, pow_one, div_one, sub_zero]
    linarith

lemma G_one (m : ℕ) : G m 1 = -m := by
  have : ∀ j ∈ Finset.range m, (((m : ℝ) - 1 - j) * 1 ^ (j + 1) - m) / (j + 1) = -1 := by
    intro j _
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [one_pow, div_eq_iff this]; ring
  rw [G, Finset.sum_congr rfl this]
  simp

lemma le_G {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) : ((m : ℝ) - 1) * u - m * m ≤ G m u := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h : ∀ j ∈ Finset.range n, -((n : ℝ) + 1) ≤
      ((((n + 1 : ℕ) : ℝ) - 1 - ((j + 1 : ℕ) : ℝ)) * u ^ (j + 1 + 1) - ((n + 1 : ℕ) : ℝ)) /
        (((j + 1 : ℕ) : ℝ) + 1) := by
    intro j hj
    have h0 : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    have h1 : 0 ≤ ((n : ℝ) + 1 - 1 - (j + 1)) * u ^ (j + 1 + 1) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : (0 : ℝ) ≤ ((n : ℝ) + 1) * (j + 1) := by positivity
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have h4 := Finset.sum_le_sum h
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  rw [G, Finset.sum_range_succ']
  refine le_trans (le_of_eq ?_) (add_le_add_left h4 _)
  push_cast
  ring

lemma exists_root {m : ℕ} (hm : 2 ≤ m) : ∃ u, 1 < u ∧ G m u = 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : Continuous (G m) := by unfold G; fun_prop
  have h1 : G m 1 ≤ 0 := by rw [G_one]; linarith
  have h2 : 0 ≤ G m ((m : ℝ) * m) :=
    le_trans (by nlinarith [mul_nonneg (mul_self_nonneg (m : ℝ)) (sub_nonneg.mpr hm')])
      (le_G (by omega) (by positivity))
  obtain ⟨u, ⟨hu1, -⟩, hu⟩ :=
    intermediate_value_Icc (by nlinarith : (1 : ℝ) ≤ m * m) hc.continuousOn ⟨h1, h2⟩
  refine ⟨u, lt_of_le_of_ne hu1 ?_, hu⟩
  rintro rfl
  rw [G_one] at hu
  linarith

lemma F_lt {m : ℕ} (hm : 2 ≤ m) {u : ℝ} (hu : 0 < u) (h : G m u = 0) {p : ℝ} (h0 : 0 ≤ p)
    (hne : p ≠ u⁻¹) : F m p < F m u⁻¹ := by
  have hq : 0 < u⁻¹ := inv_pos.mpr hu
  have hc : Continuous (F m) := by unfold F; fun_prop
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (F m) (Icc 0 u⁻¹) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hasDerivAt_F m hx.1).deriv]
      have h1 := G_lt hm hu.le ((lt_inv_comm₀ hu hx.1).mpr hx.2)
      rw [h] at h1
      exact mul_pos (pow_pos hx.1 _) h1
    exact hmono ⟨h0, hlt.le⟩ ⟨hq.le, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (F m) (Ici u⁻¹) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hq.trans hx
      rw [(hasDerivAt_F m hx0).deriv]
      have h1 := G_lt hm (inv_nonneg.mpr hx0.le) ((inv_lt_comm₀ hx0 hu).mpr hx)
      rw [h] at h1
      exact mul_neg_of_pos_of_neg (pow_pos hx0 _) h1
    exact hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-! ### The answer -/

lemma sum_Icc_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

lemma G_eq (m : ℕ) (u : ℝ) : G m u =
    ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) - j) / j * u ^ j - m * ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) := by
  rw [sum_Icc_one, sum_Icc_one, Finset.mul_sum, ← Finset.sum_sub_distrib, G]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- **The best threshold.** For `m ≥ 2` samples there is exactly one `p ∈ (0, 1)` solving the
equation below, and `θ = p ^ 2 / 4` beats every other threshold. The last clause is its chance of
success. -/
theorem best_threshold (m : ℕ) (hm : 2 ≤ m) : ∃ p ∈ Ioo (0 : ℝ) 1,
    (∀ q ∈ Ioo (0 : ℝ) 1, ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) - j) / j * q⁻¹ ^ j =
      m * ∑ j ∈ Finset.Icc 1 m, 1 / (j : ℝ) ↔ q = p) ∧
    (∀ θ : ℝ, θ ≠ p ^ 2 / 4 → winProb m θ < winProb m (p ^ 2 / 4)) ∧
    winProb m (p ^ 2 / 4) = ∑ j ∈ Finset.Icc 1 m, (p ^ (m - j) - p ^ m) / j := by
  obtain ⟨u, hu1, hu⟩ := exists_root hm
  have hu0 : 0 < u := by linarith
  have hp0 : 0 < u⁻¹ := inv_pos.mpr hu0
  have hp1 : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
  have hs : 2 * √(u⁻¹ ^ 2 / 4) = u⁻¹ := by
    rw [show u⁻¹ ^ 2 / 4 = (u⁻¹ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  have hv : winProb m (u⁻¹ ^ 2 / 4) = F m u⁻¹ := by
    rw [winProb_eq_F m (by nlinarith), hs]
  refine ⟨u⁻¹, ⟨hp0, hp1⟩, fun q hq ↦ ?_, fun θ hθ ↦ ?_, ?_⟩
  · rw [← sub_eq_zero, ← G_eq]
    constructor
    · intro h
      rcases lt_trichotomy q⁻¹ u with h1 | h1 | h1
      · have := G_lt hm (inv_nonneg.mpr hq.1.le) h1
        linarith
      · rw [← h1, inv_inv]
      · have := G_lt hm hu0.le h1
        linarith
    · rintro rfl
      rw [inv_inv, hu]
  · rw [hv]
    rcases le_or_gt θ (1 / 4) with h | h
    · rw [winProb_eq_F m h]
      refine F_lt hm hu0 hu (by positivity) fun h1 ↦ hθ ?_
      have h2 : 0 < √θ := by linarith
      have h3 : √θ ^ 2 = θ := Real.sq_sqrt (Real.sqrt_pos.mp h2).le
      calc θ = √θ ^ 2 := h3.symm
        _ = u⁻¹ ^ 2 / 4 := by rw [← h1]; ring
    · rw [winProb_of_lt m h]
      have h1 : F m 1 = 0 := by simp [F]
      rw [← h1]
      exact F_lt hm hu0 hu zero_le_one hp1.ne'
  · rw [hv, F, sum_Icc_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show m - (j + 1) = m - 1 - j by omega]
    push_cast
    rfl

/-- Two samples: the best threshold is `1/36`, and it succeeds with chance `2/3`. -/
theorem two_samples : (∀ θ : ℝ, θ ≠ 1 / 36 → winProb 2 θ < winProb 2 (1 / 36)) ∧
    winProb 2 (1 / 36) = 2 / 3 := by
  obtain ⟨p, -, hroot, hbest, hval⟩ := best_threshold 2 le_rfl
  have hp : 1 / 3 = p := (hroot (1 / 3) ⟨by norm_num, by norm_num⟩).mp (by
    norm_num [Finset.sum_Icc_succ_top])
  have h36 : (1 / 3 : ℝ) ^ 2 / 4 = 1 / 36 := by norm_num
  rw [← hp, h36] at hbest hval
  exact ⟨hbest, hval.trans (by norm_num [Finset.sum_Icc_succ_top])⟩

end Secretary.MiddleThreshold
