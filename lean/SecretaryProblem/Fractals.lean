/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# Fractals from random maps: the Sierpinski triangle and Barnsley's fern

An iterated function system is a finite list of contractions `f i` of a complete metric space.
`notebooks/markov_chain_and_ifs.ipynb` draws two fractals with the *chaos game*: start at a point
and keep applying a randomly chosen map. This file proves that this works.

* `existsUnique_attractor` (Hutchinson, 1981): there is exactly one nonempty compact set `A` with
  `A = ⋃ i, f i '' A`, the *attractor*;
* `dist_iterate_le`: any nonempty compact set turns into `A` when all the maps are applied to it
  again and again, exponentially fast in the Hausdorff distance;
* `infDist_orbit_le`: every run of the chaos game, random or not, approaches `A` exponentially
  fast;
* `chaos_game`: with probability `1`, the points that a random run comes back to again and again
  (its limit points) are exactly the points of `A`, whatever the starting point;
* `closure_range_orbit`: if the run starts in `A`, the plotted points fill out exactly `A`.

The two fractals of the notebook, with its maps and probabilities:

* `sierpinski_drawn` and `fern_drawn`: started at the origin, the chaos game draws exactly the
  attractor, with probability `1`;
* `volume_sierpinski` and `volume_fern`: both fractals have area `0`.

The proof of `chaos_game`: a point `a` of `A` can be written as `f i₁ (f i₂ (⋯ (f iₘ b)))` with
`b` in `A`. With probability `1` this list of maps is drawn infinitely often (`ae_word`, by the
second Borel–Cantelli lemma), and each time the run lands within a multiple of `K^m` of `a`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace Metric
open scoped NNReal ENNReal

namespace Fractals

variable {X ι : Type*} [MetricSpace X] {f : ι → X → X} {K : ℝ≥0}

/-! ### The attractor -/

section Attractor

variable [Finite ι] [Nonempty ι]

/-- Apply every map to a compact set and take the union. -/
def hutchinson (hf : ∀ i, ContractingWith K (f i)) (S : NonemptyCompacts X) :
    NonemptyCompacts X where
  carrier := ⋃ i, f i '' S
  isCompact' := isCompact_iUnion fun i ↦ S.isCompact.image (hf i).2.continuous
  nonempty' := nonempty_iUnion.mpr ⟨Classical.arbitrary ι, S.nonempty.image _⟩

lemma coe_hutchinson (hf : ∀ i, ContractingWith K (f i)) (S : NonemptyCompacts X) :
    (hutchinson hf S : Set X) = ⋃ i, f i '' S := rfl

/-- `hutchinson` is a contraction for the Hausdorff distance. -/
lemma contracting_hutchinson (hf : ∀ i, ContractingWith K (f i)) :
    ContractingWith K (hutchinson hf) := by
  refine ⟨(hf (Classical.arbitrary ι)).1, LipschitzWith.of_dist_le_mul fun S T ↦ ?_⟩
  have key : ∀ S T : NonemptyCompacts X, ∀ x ∈ ⋃ i, f i '' (S : Set X),
      ∃ y ∈ ⋃ i, f i '' (T : Set X), dist x y ≤ K * dist S T := by
    intro S T x hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht, hst⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty s
    refine ⟨f i t, mem_iUnion.mpr ⟨i, t, ht, rfl⟩, ((hf i).dist_le_mul s t).trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
    rw [← hst, TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hs (hausdorffEDist_ne_top_of_nonempty_of_bounded
      S.nonempty T.nonempty S.isCompact.isBounded T.isCompact.isBounded)
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  refine hausdorffDist_le_of_mem_dist (by positivity) (key S T) fun x hx ↦ ?_
  rw [dist_comm S T]
  exact key T S x hx

variable [CompleteSpace X] [Nonempty X]

/-- **Hutchinson's theorem.** Finitely many contractions of a complete metric space leave exactly
one nonempty compact set unchanged. -/
theorem existsUnique_attractor (hf : ∀ i, ContractingWith K (f i)) :
    ∃! A : NonemptyCompacts X, (A : Set X) = ⋃ i, f i '' (A : Set X) := by
  have : Nonempty (NonemptyCompacts X) := ⟨{Classical.arbitrary X}⟩
  have hc := contracting_hutchinson hf
  refine ⟨ContractingWith.fixedPoint _ hc, ?_, fun B hB ↦ ?_⟩
  · exact (congrArg (fun S : NonemptyCompacts X ↦ (S : Set X)) hc.fixedPoint_isFixedPt).symm
  · exact hc.fixedPoint_unique (SetLike.coe_injective hB.symm)

/-- The attractor of the maps `f i`. -/
noncomputable def attractor (hf : ∀ i, ContractingWith K (f i)) : NonemptyCompacts X :=
  (existsUnique_attractor hf).choose

lemma attractor_eq (hf : ∀ i, ContractingWith K (f i)) :
    (attractor hf : Set X) = ⋃ i, f i '' (attractor hf : Set X) :=
  (existsUnique_attractor hf).choose_spec.1

/-- Any other nonempty compact set that the maps leave unchanged is the attractor. -/
lemma eq_attractor (hf : ∀ i, ContractingWith K (f i)) {B : NonemptyCompacts X}
    (hB : (B : Set X) = ⋃ i, f i '' (B : Set X)) : B = attractor hf :=
  (existsUnique_attractor hf).choose_spec.2 B hB

/-- **Any starting shape becomes the attractor.** After `n` rounds the Hausdorff distance to it
has shrunk by the factor `K^n`. -/
theorem dist_iterate_le (hf : ∀ i, ContractingWith K (f i)) (S : NonemptyCompacts X) (n : ℕ) :
    dist ((hutchinson hf)^[n] S) (attractor hf) ≤ (K : ℝ) ^ n * dist S (attractor hf) := by
  have hfix : hutchinson hf (attractor hf) = attractor hf :=
    SetLike.coe_injective (attractor_eq hf).symm
  have h := ((contracting_hutchinson hf).2.iterate n).dist_le_mul S (attractor hf)
  rw [Function.iterate_fixed hfix] at h
  simpa using h

theorem tendsto_iterate (hf : ∀ i, ContractingWith K (f i)) (S : NonemptyCompacts X) :
    Tendsto (fun n ↦ (hutchinson hf)^[n] S) atTop (𝓝 (attractor hf)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (dist_iterate_le hf S) ?_
  have hK : (K : ℝ) < 1 := (hf (Classical.arbitrary ι)).1
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg hK).mul_const (dist S (attractor hf))

end Attractor

/-! ### The chaos game -/

/-- The position after `t` steps, when the maps `ω 0, ω 1, …` are applied in turn to `x`. -/
def orbit (f : ι → X → X) (ω : ℕ → ι) (x : X) : ℕ → X
  | 0 => x
  | t + 1 => f (ω t) (orbit f ω x t)

omit [MetricSpace X] in
lemma orbit_congr {ω ω' : ℕ → ι} (x : X) {t : ℕ} (h : ∀ s < t, ω s = ω' s) :
    orbit f ω x t = orbit f ω' x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [orbit, orbit, ih fun s hs ↦ h s (by omega), h t (Nat.lt_succ_self t)]

omit [MetricSpace X] in
lemma orbit_add (ω : ℕ → ι) (x : X) (t m : ℕ) :
    orbit f ω x (t + m) = orbit f (fun s ↦ ω (t + s)) (orbit f ω x t) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, orbit, orbit, ih]

/-- Two runs with the same maps approach each other. -/
lemma dist_orbit_le (hf : ∀ i, ContractingWith K (f i)) (ω : ℕ → ι) (x y : X) (t : ℕ) :
    dist (orbit f ω x t) (orbit f ω y t) ≤ (K : ℝ) ^ t * dist x y := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [orbit, orbit]
    refine ((hf _).dist_le_mul _ _).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih K.coe_nonneg

variable {A : NonemptyCompacts X}

lemma orbit_mem (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) (ω : ℕ → ι) {x : X} (hx : x ∈ A)
    (t : ℕ) : orbit f ω x t ∈ A := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    have h : f (ω t) (orbit f ω x t) ∈ (A : Set X) := by
      rw [hA]; exact mem_iUnion.mpr ⟨ω t, _, ih, rfl⟩
    exact h

/-- **Every run approaches the attractor** exponentially fast, whatever the maps chosen. -/
theorem infDist_orbit_le (hf : ∀ i, ContractingWith K (f i))
    (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) (ω : ℕ → ι) (x : X) (t : ℕ) :
    infDist (orbit f ω x t) A ≤ (K : ℝ) ^ t * infDist x A := by
  obtain ⟨b, hb, hxb⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty x
  rw [hxb]
  exact (infDist_le_dist_of_mem (orbit_mem hA ω hb t)).trans (dist_orbit_le hf ω x b t)

/-- Every point of the attractor is the end of a run of any length inside the attractor. -/
lemma exists_word (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) (m : ℕ) :
    ∀ a ∈ A, ∃ w : ℕ → ι, ∃ b ∈ A, orbit f w b m = a := by
  induction m with
  | zero =>
    intro a ha
    have h : a ∈ ⋃ i, f i '' (A : Set X) := by rw [← hA]; exact ha
    obtain ⟨i, -⟩ := mem_iUnion.mp h
    exact ⟨fun _ ↦ i, a, ha, rfl⟩
  | succ m ih =>
    intro a ha
    have h : a ∈ ⋃ i, f i '' (A : Set X) := by rw [← hA]; exact ha
    obtain ⟨i, a', ha', rfl⟩ := mem_iUnion.mp h
    obtain ⟨w, b, hb, hw⟩ := ih a' ha'
    classical
    refine ⟨Function.update w m i, b, hb, ?_⟩
    rw [orbit, Function.update_self, orbit_congr b fun s hs ↦
      Function.update_of_ne (by omega) i w, hw]

/-- If every finite list of maps turns up infinitely often, the limit points of the run are
exactly the points of the attractor. -/
theorem mapClusterPt_orbit_iff (hf : ∀ i, ContractingWith K (f i))
    (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) {ω : ℕ → ι}
    (hω : ∀ (m : ℕ) (w : Fin m → ι), ∃ᶠ t in atTop, ∀ s : Fin m, ω (t + s) = w s) (x y : X) :
    MapClusterPt y atTop (orbit f ω x) ↔ y ∈ A := by
  have hK : (K : ℝ) < 1 := by
    obtain ⟨a, ha⟩ := A.nonempty
    obtain ⟨w, -⟩ := exists_word hA 0 a ha
    exact (hf (w 0)).1
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  rw [nhds_basis_ball.mapClusterPt_iff_frequently]
  constructor
  · -- The run gets close to `y` again and again, and close to `A` for good.
    intro h
    have hlim : Tendsto (fun t ↦ infDist (orbit f ω x t) A) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ infDist_nonneg) (infDist_orbit_le hf hA ω x)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK).mul_const (infDist x A))
    have h0 : infDist y A = 0 := by
      refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) infDist_nonneg
      obtain ⟨t, h1, h2⟩ := ((h (ε / 2) (half_pos hε)).and_eventually
        (hlim.eventually_lt_const (half_pos hε))).exists
      have h3 := infDist_le_infDist_add_dist (s := (A : Set X)) (x := y) (y := orbit f ω x t)
      rw [mem_ball, dist_comm] at h1
      linarith
    exact (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr h0
  · intro hy ε hε
    obtain ⟨b₀, hb₀⟩ := A.nonempty
    -- The run stays within a distance `D` of every point of `A`.
    set D := dist x b₀ + diam (A : Set X) with hD
    have hbound : ∀ t, ∀ b ∈ A, dist (orbit f ω x t) b ≤ D := fun t b hb ↦ by
      have h1 := dist_orbit_le hf ω x b₀ t
      have h2 : (K : ℝ) ^ t * dist x b₀ ≤ dist x b₀ :=
        mul_le_of_le_one_left dist_nonneg (pow_le_one₀ hK0 hK.le)
      have h3 := dist_le_diam_of_mem A.isCompact.isBounded (orbit_mem hA ω hb₀ t) hb
      linarith [dist_triangle (orbit f ω x t) (orbit f ω b₀ t) b]
    have hlim : Tendsto (fun m : ℕ ↦ (K : ℝ) ^ m * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK).mul_const D
    obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
    obtain ⟨w, b, hb, hw⟩ := exists_word hA m y hy
    rw [frequently_atTop]
    intro N
    obtain ⟨t, ht, hword⟩ := frequently_atTop.mp (hω m fun s ↦ w s) N
    refine ⟨t + m, by omega, ?_⟩
    rw [mem_ball, orbit_add, orbit_congr _ fun s hs ↦ hword ⟨s, hs⟩, ← hw]
    calc dist (orbit f w (orbit f ω x t) m) (orbit f w b m)
        ≤ (K : ℝ) ^ m * dist (orbit f ω x t) b := dist_orbit_le hf w _ _ m
      _ ≤ (K : ℝ) ^ m * D := mul_le_mul_of_nonneg_left (hbound t b hb) (by positivity)
      _ < ε := hm

/-! ### Random choices -/

section Random

variable [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : ℕ → Ω → ι} {p : ι → ℝ}

/-- The maps are chosen independently, map `i` with probability `p i`. -/
structure RandomChoices (J : ℕ → Ω → ι) (μ : Measure Ω) (p : ι → ℝ) : Prop where
  measurable : ∀ t, Measurable (J t)
  indep : iIndepFun J μ
  prob : ∀ t i, μ.real {ω | J t ω = i} = p i

omit [Fintype ι] in
/-- **Every finite list of maps is drawn infinitely often**, with probability `1`. -/
theorem ae_word (hJ : RandomChoices J μ p) [IsProbabilityMeasure μ] (hp : ∀ i, 0 < p i) (m : ℕ)
    (w : Fin m → ι) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ∀ s : Fin m, J (t + s) ω = w s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ae_of_all _ fun ω ↦ Frequently.of_forall fun t s ↦ s.elim0
  -- Look at the disjoint blocks `[m k, m k + m)`.
  let g : ℕ × Fin m → ℕ := fun q ↦ m * q.1 + q.2
  have hg : Function.Injective g := by
    rintro ⟨k, s⟩ ⟨k', s'⟩ h
    have h' : m * k + s = m * k' + s' := h
    have h1 := congrArg (· / m) h'
    simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt s.isLt, Nat.div_eq_of_lt s'.isLt,
      add_zero] at h1
    subst h1
    exact Prod.ext rfl (Fin.ext (by simpa using h'))
  have hind : iIndepFun (fun q ↦ J (g q)) μ := hJ.indep.precomp hg
  let F : ℕ → Set Ω := fun k ↦ ⋂ s : Fin m, J (g (k, s)) ⁻¹' {w s}
  have hFm : ∀ k, MeasurableSet (F k) := fun k ↦
    MeasurableSet.iInter fun s ↦ hJ.measurable _ (measurableSet_singleton _)
  have hmul : ∀ S : Finset ℕ, μ (⋂ k ∈ S, F k) = ∏ k ∈ S, ∏ s, μ (J (g (k, s)) ⁻¹' {w s}) := by
    intro S
    have h := hind.measure_inter_preimage_eq_mul (S ×ˢ Finset.univ) (sets := fun q ↦ {w q.2})
      fun q _ ↦ measurableSet_singleton _
    rw [Finset.prod_product] at h
    rw [← h]
    congr 1
    ext ω
    simp only [F, mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
    exact ⟨fun H k s hk ↦ H k hk s, fun H k hk s ↦ H k s hk⟩
  have hone : ∀ k, μ (F k) = ∏ s, μ (J (g (k, s)) ⁻¹' {w s}) := fun k ↦ by
    simpa using hmul {k}
  have hindS : iIndepSet F μ := by
    rw [iIndepSet_iff_meas_biInter hFm]
    intro S
    rw [hmul S]
    exact Finset.prod_congr rfl fun k _ ↦ (hone k).symm
  -- All blocks have the same positive probability.
  have hprob : ∀ t i, μ (J t ⁻¹' {i}) = ENNReal.ofReal (p i) := fun t i ↦ by
    rw [← hJ.prob t i, ofReal_measureReal]; rfl
  have hsum : ∑' k, μ (F k) = ∞ := by
    simp only [hone, hprob]
    refine ENNReal.tsum_const_eq_top_of_ne_zero ?_
    exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ (ENNReal.ofReal_pos.mpr (hp _)).ne'
  have h1 := measure_limsup_eq_one hFm hindS hsum
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup F atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hFm)).mpr h1
  filter_upwards [h2] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  rw [frequently_atTop] at hω ⊢
  intro N
  obtain ⟨k, hk, hkF⟩ := hω N
  refine ⟨m * k, hk.trans (Nat.le_mul_of_pos_left k hm), fun s ↦ ?_⟩
  exact mem_iInter.mp hkF s

omit [Fintype ι] in
/-- **The chaos game works.** With probability `1`, for every starting point, the limit points of
the random run are exactly the points of the attractor. -/
theorem chaos_game [Finite ι] (hf : ∀ i, ContractingWith K (f i))
    (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) (hJ : RandomChoices J μ p)
    [IsProbabilityMeasure μ] (hp : ∀ i, 0 < p i) :
    ∀ᵐ ω ∂μ, ∀ x y, MapClusterPt y atTop (orbit f (fun t ↦ J t ω) x) ↔ y ∈ A := by
  have h : ∀ᵐ ω ∂μ, ∀ (m : ℕ) (w : Fin m → ι), ∃ᶠ t in atTop, ∀ s : Fin m, J (t + s) ω = w s :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun w ↦ ae_word hJ hp m w
  filter_upwards [h] with ω hω
  exact mapClusterPt_orbit_iff hf hA hω

omit [Fintype ι] in
/-- **The plotted points fill out the attractor.** If the run starts in the attractor, then with
probability `1` the closure of the set of visited points is the attractor. -/
theorem closure_range_orbit [Finite ι] (hf : ∀ i, ContractingWith K (f i))
    (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) (hJ : RandomChoices J μ p)
    [IsProbabilityMeasure μ] (hp : ∀ i, 0 < p i) {x : X} (hx : x ∈ A) :
    ∀ᵐ ω ∂μ, closure (range (orbit f (fun t ↦ J t ω) x)) = A := by
  filter_upwards [chaos_game hf hA hJ hp] with ω hω
  refine Subset.antisymm (closure_minimal ?_ A.isCompact.isClosed) fun y hy ↦ ?_
  · rintro _ ⟨t, rfl⟩
    exact orbit_mem hA _ hx t
  · rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨t, ht⟩ := (((hω x y).mpr hy).frequently hU).exists
    exact ⟨_, ht, t, rfl⟩

/-- Random choices with any given positive probabilities exist. -/
theorem exists_randomChoices (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) :
    ∃ (μ : Measure (ℕ → ι)) (_ : IsProbabilityMeasure μ),
      RandomChoices (fun t ω ↦ ω t) μ p := by
  let P : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp i).le, h1, ENNReal.ofReal_one])
  refine ⟨Measure.infinitePi fun _ ↦ P.toMeasure, inferInstance, fun t ↦ measurable_pi_apply t,
    ?_, fun t i ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  · have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P.toMeasure) t).measureReal_preimage
      (measurableSet_singleton i).nullMeasurableSet
    change (Measure.infinitePi fun _ : ℕ ↦ P.toMeasure).real ((fun ω ↦ ω t) ⁻¹' {i}) = _
    rw [h, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    simp [P, (hp i).le]

end Random

/-- The fixed point of any of the maps lies in the attractor. -/
lemma mem_of_fixed (hf : ∀ i, ContractingWith K (f i))
    (hA : (A : Set X) = ⋃ i, f i '' (A : Set X)) {i : ι} {x : X} (hx : f i x = x) : x ∈ A := by
  have hK : (K : ℝ) < 1 := (hf i).1
  have horb : ∀ t, orbit f (fun _ ↦ i) x t = x := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [orbit, ih, hx]
  have h1 := infDist_orbit_le hf hA (fun _ ↦ i) x 1
  rw [horb, pow_one] at h1
  have h0 : infDist x A = 0 := by
    have := infDist_nonneg (x := x) (s := (A : Set X))
    nlinarith
  exact (A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty).mpr h0

/-! ### Affine maps of the plane -/

/-- The affine map `(x, y) ↦ (a x + b y + e, c x + d y + g)`. -/
def affine (a b c d e g : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a * x.1 + b * x.2 + e, c * x.1 + d * x.2 + g)

/-- An affine map is a contraction, for the maximum distance on `ℝ × ℝ`, if the absolute values
in each row of its matrix add up to less than `1`. (That distance gives the usual topology, so
the attractor and the limit points do not depend on this choice.) -/
lemma contracting_affine {a b c d e g : ℝ} (hK : K < 1) (h1 : |a| + |b| ≤ K)
    (h2 : |c| + |d| ≤ K) : ContractingWith K (affine a b c d e g) := by
  have key : ∀ a b e : ℝ, |a| + |b| ≤ K → ∀ x y : ℝ × ℝ,
      |(a * x.1 + b * x.2 + e) - (a * y.1 + b * y.2 + e)| ≤ K * dist x y := by
    intro a b e h x y
    have hx : |x.1 - y.1| ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hy : |x.2 - y.2| ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
    calc |(a * x.1 + b * x.2 + e) - (a * y.1 + b * y.2 + e)|
        = |a * (x.1 - y.1) + b * (x.2 - y.2)| := by congr 1; ring
      _ ≤ |a| * |x.1 - y.1| + |b| * |x.2 - y.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |a| * dist x y + |b| * dist x y := by gcongr
      _ = (|a| + |b|) * dist x y := by ring
      _ ≤ K * dist x y := mul_le_mul_of_nonneg_right h dist_nonneg
  refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Prod.dist_eq]
  exact max_le (key a b e h1 x y) (key c d g h2 x y)

/-- An affine map multiplies areas by the absolute value of its determinant. -/
lemma volume_image_affine (a b c d e g : ℝ) (s : Set (ℝ × ℝ)) :
    volume (affine a b c d e g '' s) = ENNReal.ofReal |a * d - b * c| * volume s := by
  let L := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![a, b; c, d]
  have h : affine a b c d e g '' s = (fun x ↦ x + (e, g)) '' (L '' s) := by
    rw [image_image]
    refine image_congr fun x _ ↦ ?_
    rw [Matrix.toLin_finTwoProd_apply]
    rfl
  rw [h, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]

/-- If the area factors of the maps add up to less than `1`, the attractor has area `0`. -/
lemma volume_attractor_eq_zero [Fintype ι] {f : ι → ℝ × ℝ → ℝ × ℝ} {A : NonemptyCompacts (ℝ × ℝ)}
    (hA : (A : Set (ℝ × ℝ)) = ⋃ i, f i '' (A : Set (ℝ × ℝ))) {δ : ι → ℝ} (h0 : ∀ i, 0 ≤ δ i)
    (hvol : ∀ i s, volume (f i '' s) = ENNReal.ofReal (δ i) * volume s) (hδ : ∑ i, δ i < 1) :
    volume (A : Set (ℝ × ℝ)) = 0 := by
  by_contra hne
  have htop : volume (A : Set (ℝ × ℝ)) ≠ ∞ := A.isCompact.measure_lt_top.ne
  have h : volume (A : Set (ℝ × ℝ)) ≤ ENNReal.ofReal (∑ i, δ i) * volume (A : Set (ℝ × ℝ)) := by
    calc volume (A : Set (ℝ × ℝ)) = volume (⋃ i, f i '' (A : Set (ℝ × ℝ))) := by rw [← hA]
      _ ≤ ∑ i, volume (f i '' (A : Set (ℝ × ℝ))) := measure_iUnion_fintype_le _ _
      _ = _ := by
          rw [Finset.sum_congr rfl fun i _ ↦ hvol i _, ← Finset.sum_mul,
            ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
  have hlt : ENNReal.ofReal (∑ i, δ i) * volume (A : Set (ℝ × ℝ)) <
      1 * volume (A : Set (ℝ × ℝ)) :=
    (ENNReal.mul_lt_mul_iff_left hne htop).mpr (by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hδ)
  rw [one_mul] at hlt
  exact absurd h (not_le.mpr hlt)

/-! ### The Sierpinski triangle -/

/-- The three maps of the notebook: halve all distances, then move towards one of the corners
`(0, 0)`, `(1, 0)` and `(1/2, √3/2)`. -/
noncomputable def sierpinskiMap : Fin 3 → ℝ × ℝ → ℝ × ℝ :=
  ![affine (1 / 2) 0 0 (1 / 2) 0 0, affine (1 / 2) 0 0 (1 / 2) (1 / 2) 0,
    affine (1 / 2) 0 0 (1 / 2) (1 / 4) (Real.sqrt 3 / 4)]

lemma contracting_sierpinski : ∀ i, ContractingWith (1 / 2) (sierpinskiMap i) := by
  have h : ∀ e g : ℝ, ContractingWith (1 / 2) (affine (1 / 2) 0 0 (1 / 2) e g) := fun e g ↦
    contracting_affine (by rw [← NNReal.coe_lt_coe]; norm_num) (by norm_num) (by norm_num)
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  exact ⟨h _ _, h _ _, h _ _⟩

/-- The Sierpinski triangle: the only nonempty compact set that the three maps leave
unchanged. -/
noncomputable def sierpinski : NonemptyCompacts (ℝ × ℝ) := attractor contracting_sierpinski

/-- **The chaos game draws the Sierpinski triangle.** Started at the origin and choosing each of
the three maps with probability `1/3`, the visited points fill out exactly the Sierpinski
triangle, with probability `1`. -/
theorem sierpinski_drawn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin 3} (hJ : RandomChoices J μ fun _ ↦ 1 / 3) :
    ∀ᵐ ω ∂μ, closure (range (orbit sierpinskiMap (fun t ↦ J t ω) (0, 0))) = sierpinski := by
  refine closure_range_orbit contracting_sierpinski (attractor_eq _) hJ (fun _ ↦ by norm_num) ?_
  refine mem_of_fixed contracting_sierpinski (attractor_eq _) (i := 0) ?_
  simp [sierpinskiMap, affine]

/-- **The Sierpinski triangle has area `0`.** -/
theorem volume_sierpinski : volume (sierpinski : Set (ℝ × ℝ)) = 0 := by
  refine volume_attractor_eq_zero (attractor_eq contracting_sierpinski) (δ := fun _ ↦ 1 / 4)
    (fun _ ↦ by norm_num) ?_ (by rw [Fin.sum_univ_three]; norm_num)
  have h : ∀ (e g : ℝ) (s : Set (ℝ × ℝ)), volume (affine (1 / 2) 0 0 (1 / 2) e g '' s) =
      ENNReal.ofReal (1 / 4) * volume s := fun e g s ↦ by
    rw [volume_image_affine]; norm_num
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  exact ⟨h _ _, h _ _, h _ _⟩

/-! ### Barnsley's fern -/

/-- The four maps of the notebook: the stem, the main frond, and the left and right leaflets. -/
noncomputable def fernMap : Fin 4 → ℝ × ℝ → ℝ × ℝ :=
  ![affine 0 0 0 0.16 0 0, affine 0.85 0.04 (-0.04) 0.85 0 1.6,
    affine 0.2 (-0.26) 0.23 0.22 0 1.6, affine (-0.15) 0.28 0.26 0.24 0 0.44]

/-- The probabilities of the notebook. -/
noncomputable def fernProb : Fin 4 → ℝ := ![0.01, 0.85, 0.07, 0.07]

lemma forall_fin_four {P : Fin 4 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

lemma contracting_fern : ∀ i, ContractingWith 0.89 (fernMap i) := by
  have hK : (0.89 : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
  rw [forall_fin_four]
  refine ⟨contracting_affine hK ?_ ?_, contracting_affine hK ?_ ?_, contracting_affine hK ?_ ?_,
    contracting_affine hK ?_ ?_⟩ <;> norm_num [abs_of_pos, abs_of_neg]

/-- Barnsley's fern: the only nonempty compact set that the four maps leave unchanged. -/
noncomputable def fern : NonemptyCompacts (ℝ × ℝ) := attractor contracting_fern

/-- **The chaos game draws Barnsley's fern.** Started at the origin, with the maps and
probabilities of the notebook, the visited points fill out exactly the fern, with
probability `1`. -/
theorem fern_drawn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : ℕ → Ω → Fin 4} (hJ : RandomChoices J μ fernProb) :
    ∀ᵐ ω ∂μ, closure (range (orbit fernMap (fun t ↦ J t ω) (0, 0))) = fern := by
  refine closure_range_orbit contracting_fern (attractor_eq _) hJ ?_ ?_
  · rw [forall_fin_four]
    norm_num [fernProb]
  · refine mem_of_fixed contracting_fern (attractor_eq _) (i := 0) ?_
    simp [fernMap, affine]

/-- **Barnsley's fern has area `0`**: the area factors of its maps are `0`, `0.7241`, `0.1038`
and `0.1088`, which add up to `0.9367`. -/
theorem volume_fern : volume (fern : Set (ℝ × ℝ)) = 0 := by
  refine volume_attractor_eq_zero (attractor_eq contracting_fern)
    (δ := ![0, 0.7241, 0.1038, 0.1088]) ?_ ?_ ?_
  · rw [forall_fin_four]
    norm_num
  · rw [forall_fin_four]
    refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩ <;>
      refine (volume_image_affine _ _ _ _ _ _ s).trans ?_ <;> congr 2 <;>
      norm_num [abs_of_pos, abs_of_neg]
  · rw [Fin.sum_univ_four]
    norm_num

end Fractals
