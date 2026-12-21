/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# Stationary distributions of finite Markov chains

A chain on a finite set `S` has a transition matrix `P`, whose rows are probability
distributions (`P ∈ rowStochastic ℝ S`). A distribution `π` is stationary if `π P = π`. This file
proves the theory behind `notebooks/stationary_distributions.ipynb`.

* `exists_stationary`: every finite chain has a stationary distribution;
* `existsUnique_stationary`: if every state can be reached from every other one, there is exactly
  one, and it gives every state positive probability (`stationary_pos`);
* `null_vector_eq`: then every vector with `v P = v` is a multiple of it. So the notebook's method,
  to take a vector in the null space of `(P - I)ᵀ` and divide by its sum, gives the stationary
  distribution (`stationary_of_null_vector`);
* `tendsto_average`: the distribution averaged over the first `n` steps tends to it, from any
  start. This needs no aperiodicity;
* `l1_pow_le` and `tendsto_pow`: if all the entries of some power of `P` are positive, the
  distribution after `n` steps tends to it as well, exponentially fast.

The examples of the notebooks:

* `example_one`: `(1/3, 2/3)` is the only stationary distribution of Example 1, and the chain
  converges to it;
* `example_two`: the stationary distributions of Example 2, which has two absorbing classes, are
  exactly the mixtures of `(1/3, 2/3, 0)` and `(0, 0, 1)`;
* `three_state`: the three-state chain of `markov_chain_and_ifs.ipynb` converges to the uniform
  distribution.

The uniqueness proof is short. If `σ P = σ` and the entries of `σ` add up to `0`, then `|σ|` and
the positive and negative parts of `σ` are invariant too. In an irreducible chain an invariant
nonnegative vector is `0` or positive everywhere, and the two parts cannot both be positive.
-/

open Finset Filter Topology Matrix

namespace Stationary

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π μ σ : S → ℝ}

variable (S) in
/-- The probability distributions on `S`. -/
def distributions : Set (S → ℝ) := {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}

variable (S) in
omit [DecidableEq S] in
lemma isCompact_distributions : IsCompact (distributions S) := by
  refine (isCompact_univ_pi fun _ : S ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun μ hμ i _ ↦ ⟨hμ.1 i, ?_⟩
  · have h1 : IsClosed {μ : S → ℝ | ∀ i, 0 ≤ μ i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {μ : S → ℝ | ∑ i, μ i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const
    exact h1.inter h2
  · rw [← hμ.2]
    exact single_le_sum (fun j _ ↦ hμ.1 j) (mem_univ i)

/-- Starting in a fixed state. -/
lemma single_mem_distributions (i : S) : Pi.single i (1 : ℝ) ∈ distributions S :=
  ⟨fun j ↦ by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

/-- `π` is a stationary distribution of the chain with transition matrix `P`. -/
structure IsStationary (P : Matrix S S ℝ) (π : S → ℝ) : Prop where
  mem : π ∈ distributions S
  invariant : π ᵥ* P = π

omit [DecidableEq S] in
lemma vecMul_apply (σ : S → ℝ) (P : Matrix S S ℝ) (j : S) : (σ ᵥ* P) j = ∑ i, σ i * P i j := rfl

/-! ### One step of the chain -/

/-- A step does not change the sum of the entries. -/
lemma sum_vecMul (hP : P ∈ rowStochastic ℝ S) (σ : S → ℝ) : ∑ j, (σ ᵥ* P) j = ∑ i, σ i := by
  simp only [vecMul_apply]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sum_row_of_mem_rowStochastic hP, mul_one]

/-- A step takes distributions to distributions. -/
lemma vecMul_mem (hP : P ∈ rowStochastic ℝ S) (hμ : μ ∈ distributions S) :
    μ ᵥ* P ∈ distributions S :=
  ⟨fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (hμ.1 i) (nonneg_of_mem_rowStochastic hP),
    by rw [sum_vecMul hP, hμ.2]⟩

lemma pow_mem_rowStochastic (hP : P ∈ rowStochastic ℝ S) (k : ℕ) : P ^ k ∈ rowStochastic ℝ S :=
  pow_mem hP k

lemma vecMul_pow_eq (h : σ ᵥ* P = σ) (k : ℕ) : σ ᵥ* P ^ k = σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← vecMul_vecMul, ih, h]

/-- The total absolute value `∑ |σ i|`. For two distributions, half of `l1 (μ - ν)` is the total
variation distance. -/
def l1 (σ : S → ℝ) : ℝ := ∑ i, |σ i|

omit [DecidableEq S] in
lemma l1_nonneg (σ : S → ℝ) : 0 ≤ l1 σ := sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq S] in
lemma abs_le_l1 (σ : S → ℝ) (i : S) : |σ i| ≤ l1 σ :=
  single_le_sum (f := fun i ↦ |σ i|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

/-! ### Uniqueness -/

/-- The absolute value of an invariant vector is invariant. -/
lemma abs_invariant (hP : P ∈ rowStochastic ℝ S) (h : σ ᵥ* P = σ) :
    (fun i ↦ |σ i|) ᵥ* P = fun i ↦ |σ i| := by
  have hle : ∀ j ∈ (univ : Finset S), |σ j| ≤ ((fun i ↦ |σ i|) ᵥ* P) j := fun j _ ↦ by
    conv_lhs => rw [← h, vecMul_apply]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]
  have heq := (sum_eq_sum_iff_of_le hle).mp (sum_vecMul hP _).symm
  funext j
  exact (heq j (mem_univ j)).symm

omit [DecidableEq S] in
/-- In an irreducible chain, an invariant nonnegative vector that is not `0` is positive
everywhere. -/
lemma pos_of_invariant (hirr : P.IsIrreducible) (h0 : ∀ i, 0 ≤ σ i) (h : σ ᵥ* P = σ) {i : S}
    (hi : 0 < σ i) (j : S) : 0 < σ j := by
  classical
  obtain ⟨k, -, hk⟩ := (isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr i j
  have hpow : ∀ a, 0 ≤ (P ^ k) a j := fun a ↦ by
    have : ∀ k a b, 0 ≤ (P ^ k) a b := fun k ↦ by
      induction k with
      | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
      | succ k ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (hirr.nonneg c b)
    exact this k a j
  rw [← vecMul_pow_eq h k, vecMul_apply]
  exact (mul_pos hi hk).trans_le
    (single_le_sum (f := fun a ↦ σ a * (P ^ k) a j) (fun a _ ↦ mul_nonneg (h0 a) (hpow a))
      (mem_univ i))

/-- In an irreducible chain, an invariant vector whose entries add up to `0` is `0`. -/
theorem eq_zero_of_invariant (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (h : σ ᵥ* P = σ) (hsum : ∑ i, σ i = 0) : σ = 0 := by
  have habs := abs_invariant hP h
  -- The positive part and the negative part (each times 2) are invariant.
  have hpos : (fun i ↦ |σ i| + σ i) ᵥ* P = fun i ↦ |σ i| + σ i := by
    change ((fun i ↦ |σ i|) + σ) ᵥ* P = _
    rw [add_vecMul, habs, h]; rfl
  have hneg : (fun i ↦ |σ i| - σ i) ᵥ* P = fun i ↦ |σ i| - σ i := by
    change ((fun i ↦ |σ i|) - σ) ᵥ* P = _
    rw [sub_vecMul, habs, h]; rfl
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ 0 := Function.ne_iff.mp hne
  -- Some entry is positive and some entry is negative.
  obtain ⟨a, -, ha⟩ : ∃ a ∈ univ, 0 < σ a :=
    exists_pos_of_sum_zero_of_exists_nonzero σ hsum ⟨i, mem_univ i, hi⟩
  obtain ⟨b, -, hb⟩ : ∃ b ∈ univ, 0 < -σ b :=
    exists_pos_of_sum_zero_of_exists_nonzero (fun i ↦ -σ i)
      (by rw [sum_neg_distrib, hsum, neg_zero])
      ⟨i, mem_univ i, neg_ne_zero.mpr hi⟩
  have h1 := pos_of_invariant hirr (fun i ↦ by linarith [neg_abs_le (σ i)]) hpos
    (i := a) (by positivity) b
  rw [abs_of_neg (by linarith)] at h1
  linarith

/-- **The null space is a line.** In an irreducible chain, every vector with `v P = v` is a
multiple of the stationary distribution, namely `(∑ v) π`. -/
theorem null_vector_eq (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : IsStationary P π) {v : S → ℝ} (hv : v ᵥ* P = v) : v = (∑ i, v i) • π := by
  refine sub_eq_zero.mp (eq_zero_of_invariant hP hirr ?_ ?_)
  · rw [sub_vecMul, hv, smul_vecMul, hπ.invariant]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_sub_distrib, ← mul_sum, hπ.mem.2, mul_one, sub_self]

theorem stationary_unique (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : IsStationary P π) (hμ : IsStationary P μ) : μ = π := by
  have h := null_vector_eq hP hirr hπ hμ.invariant
  rwa [hμ.mem.2, one_smul] at h

omit [DecidableEq S] in
/-- The stationary distribution of an irreducible chain gives every state positive
probability. -/
theorem stationary_pos (hirr : P.IsIrreducible) (hπ : IsStationary P π) (j : S) : 0 < π j := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < π i := exists_lt_of_sum_lt (by
    rw [hπ.mem.2, sum_const_zero]; exact one_pos)
  exact pos_of_invariant hirr hπ.mem.1 hπ.invariant hi j

/-- `v P = v` says that `v` is in the null space of `(P - I)ᵀ`, as in the notebook. -/
lemma vecMul_eq_iff_null (v : S → ℝ) : v ᵥ* P = v ↔ (P - 1)ᵀ *ᵥ v = 0 := by
  rw [mulVec_transpose, vecMul_sub, vecMul_one, sub_eq_zero]

/-! ### Existence, and time averages -/

/-- The distribution after `k` steps, averaged over `k = 0, …, n`. -/
noncomputable def average (P : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) : S → ℝ :=
  (1 / ((n : ℝ) + 1)) • ∑ k ∈ range (n + 1), μ ᵥ* P ^ k

lemma average_mem (hP : P ∈ rowStochastic ℝ S) (hμ : μ ∈ distributions S) (n : ℕ) :
    average P μ n ∈ distributions S := by
  have h := fun k ↦ vecMul_mem (pow_mem_rowStochastic hP k) hμ
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold average
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ (h k).1 i)
  · unfold average
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← mul_sum, sum_comm, sum_congr rfl fun k _ ↦ (h k).2, sum_const, card_range, nsmul_eq_mul,
      mul_one]
    push_cast
    exact one_div_mul_cancel hn

/-- One more step changes the average by at most `1/(n + 1)` in each entry. -/
lemma abs_average_step_le (hP : P ∈ rowStochastic ℝ S) (hμ : μ ∈ distributions S) (n : ℕ) (i : S) :
    |(average P μ n ᵥ* P - average P μ n) i| ≤ 1 / ((n : ℝ) + 1) := by
  have h : average P μ n ᵥ* P - average P μ n =
      (1 / ((n : ℝ) + 1)) • (μ ᵥ* P ^ (n + 1) - μ) := by
    have h1 : (∑ k ∈ range (n + 1), μ ᵥ* P ^ k) ᵥ* P = ∑ k ∈ range (n + 1), μ ᵥ* P ^ (k + 1) := by
      rw [Matrix.sum_vecMul]
      exact sum_congr rfl fun k _ ↦ by rw [vecMul_vecMul, ← pow_succ]
    unfold average
    rw [smul_vecMul, ← smul_sub, h1, ← sum_sub_distrib,
      sum_range_sub (fun k ↦ μ ᵥ* P ^ k) (n + 1), pow_zero, vecMul_one]
  have h1 := vecMul_mem (pow_mem_rowStochastic hP (n + 1)) hμ
  have hle : ∀ {ν : S → ℝ}, ν ∈ distributions S → ν i ≤ 1 := fun {ν} hν ↦ by
    rw [← hν.2]; exact single_le_sum (fun j _ ↦ hν.1 j) (mem_univ i)
  rw [h, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Pi.sub_apply, abs_le]
  constructor <;> linarith [h1.1 i, hμ.1 i, hle h1, hle hμ]

/-- Every limit point of the averages is stationary. -/
lemma stationary_of_mapClusterPt (hP : P ∈ rowStochastic ℝ S) (hμ : μ ∈ distributions S)
    {x : S → ℝ} (hx : x ∈ distributions S) (h : MapClusterPt x atTop (average P μ)) :
    IsStationary P x := by
  refine ⟨hx, ?_⟩
  obtain ⟨φ, hφ, hlim⟩ := h.tendsto_subseq
  have hcont : Continuous fun v : S → ℝ ↦ v ᵥ* P - v :=
    (continuous_id.matrix_vecMul continuous_const).sub continuous_id
  have h1 := (hcont.tendsto x).comp hlim
  have h2 : Tendsto (fun n ↦ average P μ (φ n) ᵥ* P - average P μ (φ n)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    refine squeeze_zero_norm (fun n ↦ abs_average_step_le hP hμ (φ n) i) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- **Every finite chain has a stationary distribution.** -/
theorem exists_stationary [Nonempty S] (hP : P ∈ rowStochastic ℝ S) : ∃ π, IsStationary P π := by
  have hμ := single_mem_distributions (Classical.arbitrary S)
  obtain ⟨x, hx, h⟩ := (isCompact_distributions S).exists_mapClusterPt (f := atTop)
    (u := average P (Pi.single (Classical.arbitrary S) 1))
    (tendsto_principal.mpr (Eventually.of_forall (average_mem hP hμ)))
  exact ⟨x, stationary_of_mapClusterPt hP hμ hx h⟩

/-- **An irreducible finite chain has exactly one stationary distribution.** -/
theorem existsUnique_stationary [Nonempty S] (hP : P ∈ rowStochastic ℝ S)
    (hirr : P.IsIrreducible) : ∃! π, IsStationary P π := by
  obtain ⟨π, hπ⟩ := exists_stationary hP
  exact ⟨π, hπ, fun _ hμ ↦ stationary_unique hP hirr hπ hμ⟩

/-- **The notebook's method is correct.** In an irreducible chain, any vector in the null space of
`(P - I)ᵀ` whose entries do not add up to `0`, divided by their sum, is the stationary
distribution. -/
theorem stationary_of_null_vector [Nonempty S] (hP : P ∈ rowStochastic ℝ S)
    (hirr : P.IsIrreducible) {v : S → ℝ} (hv : (P - 1)ᵀ *ᵥ v = 0) (hs : ∑ i, v i ≠ 0) :
    IsStationary P ((∑ i, v i)⁻¹ • v) := by
  obtain ⟨π, hπ⟩ := exists_stationary hP
  have h := null_vector_eq hP hirr hπ ((vecMul_eq_iff_null v).mpr hv)
  have : (∑ i, v i)⁻¹ • v = π := by
    conv_lhs => rw [h]
    rw [smul_smul]
    have e : ∑ i, ((∑ i, v i) • π) i = ∑ i, v i := by rw [← h]
    rw [e, inv_mul_cancel₀ hs, one_smul]
  rwa [this]

/-- **Time averages converge** to the stationary distribution of an irreducible chain, from any
starting distribution. -/
theorem tendsto_average (hP : P ∈ rowStochastic ℝ S) (hirr : P.IsIrreducible)
    (hπ : IsStationary P π) (hμ : μ ∈ distributions S) :
    Tendsto (average P μ) atTop (𝓝 π) :=
  (isCompact_distributions S).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (average_mem hP hμ)) fun _ hx h ↦
      stationary_unique hP hirr hπ (stationary_of_mapClusterPt hP hμ hx h)

/-! ### Exponential convergence -/

/-- A step never increases the total absolute value. -/
lemma l1_vecMul_le (hP : P ∈ rowStochastic ℝ S) (σ : S → ℝ) : l1 (σ ᵥ* P) ≤ l1 σ := by
  unfold l1
  rw [← sum_vecMul hP fun i ↦ |σ i|]
  refine sum_le_sum fun j _ ↦ (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hP)]

/-- **Doeblin's contraction.** If all entries of `Q` are at least `δ`, a step shrinks the total
absolute value of a vector with sum `0` by the factor `1 - |S| δ`. -/
lemma l1_contract {Q : Matrix S S ℝ} (hQ : Q ∈ rowStochastic ℝ S) {δ : ℝ} (hδ : ∀ i j, δ ≤ Q i j)
    (hsum : ∑ i, σ i = 0) : l1 (σ ᵥ* Q) ≤ (1 - Fintype.card S * δ) * l1 σ := by
  have h : ∀ j, |(σ ᵥ* Q) j| ≤ ∑ i, |σ i| * (Q i j - δ) := fun j ↦ by
    have e : (σ ᵥ* Q) j = ∑ i, σ i * (Q i j - δ) := by
      simp only [vecMul_apply, mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero]
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hδ i j))]
  calc l1 (σ ᵥ* Q) ≤ ∑ j, ∑ i, |σ i| * (Q i j - δ) := sum_le_sum fun j _ ↦ h j
    _ = ∑ i, |σ i| * (1 - Fintype.card S * δ) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sum, sum_sub_distrib, sum_row_of_mem_rowStochastic hQ, sum_const, card_univ,
          nsmul_eq_mul]
    _ = _ := by rw [← sum_mul, mul_comm]; rfl

/-- **Exponential convergence.** If all entries of `P ^ k` are at least `δ`, the distance to the
stationary distribution shrinks by the factor `1 - |S| δ` every `k` steps. -/
theorem l1_pow_le (hP : P ∈ rowStochastic ℝ S) (hπ : IsStationary P π) (hμ : μ ∈ distributions S)
    {k : ℕ} {δ : ℝ} (hδ : ∀ i j, δ ≤ (P ^ k) i j) (hδ1 : Fintype.card S * δ ≤ 1) (n r : ℕ) :
    l1 (μ ᵥ* P ^ (k * n + r) - π) ≤ (1 - Fintype.card S * δ) ^ n * l1 (μ - π) := by
  have key : ∀ m, μ ᵥ* P ^ m - π = (μ - π) ᵥ* P ^ m := fun m ↦ by
    rw [sub_vecMul, vecMul_pow_eq hπ.invariant]
  have hblock : ∀ n, l1 ((μ - π) ᵥ* P ^ (k * n)) ≤
      (1 - Fintype.card S * δ) ^ n * l1 (μ - π) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : ∑ i, ((μ - π) ᵥ* P ^ (k * n)) i = 0 := by
        rw [sum_vecMul (pow_mem_rowStochastic hP _)]
        simp only [Pi.sub_apply]
        rw [sum_sub_distrib, hμ.2, hπ.mem.2, sub_self]
      rw [mul_add, mul_one, pow_add, ← vecMul_vecMul]
      refine (l1_contract (pow_mem_rowStochastic hP k) hδ hs).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
  rw [key, pow_add, ← vecMul_vecMul]
  exact (l1_vecMul_le (pow_mem_rowStochastic hP r) _).trans (hblock n)

/-- **Convergence to the stationary distribution.** If all entries of some power of `P` are
positive, then from any starting distribution, the distribution after `n` steps tends to the
stationary one. -/
theorem tendsto_pow (hP : P ∈ rowStochastic ℝ S) (hprim : P.IsPrimitive) (hπ : IsStationary P π)
    (hμ : μ ∈ distributions S) : Tendsto (fun n ↦ μ ᵥ* P ^ n) atTop (𝓝 π) := by
  obtain ⟨i₀, -, -⟩ : ∃ i ∈ univ, 0 < π i := exists_lt_of_sum_lt (by
    rw [hπ.mem.2, sum_const_zero]; exact one_pos)
  have : Nonempty S := ⟨i₀⟩
  obtain ⟨k, hk, hpos⟩ := hprim.exists_pos_pow
  -- The smallest entry of `P ^ k`.
  obtain ⟨q, hq⟩ := Finite.exists_min fun q : S × S ↦ (P ^ k) q.1 q.2
  set δ := (P ^ k) q.1 q.2 with hδdef
  have hδ : ∀ i j, δ ≤ (P ^ k) i j := fun i j ↦ hq (i, j)
  have hδ0 : 0 < δ := hpos _ _
  have hδ1 : Fintype.card S * δ ≤ 1 := by
    rw [← sum_row_of_mem_rowStochastic (pow_mem_rowStochastic hP k) i₀, ← nsmul_eq_mul,
      ← card_univ, ← sum_const]
    exact sum_le_sum fun j _ ↦ hδ i₀ j
  have hc : (0 : ℝ) < Fintype.card S * δ :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hδ0
  have hdiv : Tendsto (fun n ↦ n / k) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have hlim : Tendsto (fun n ↦ (1 - Fintype.card S * δ) ^ (n / k) * l1 (μ - π)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1)
      (by linarith)).comp hdiv).mul_const (l1 (μ - π))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  have h := l1_pow_le hP hπ hμ hδ hδ1 (n / k) (n % k)
  rw [Nat.div_add_mod] at h
  exact (abs_le_l1 (μ ᵥ* P ^ n - π) i).trans h

omit [DecidableEq S] in
/-- A chain whose columns also add up to `1` has the uniform distribution as a stationary
distribution. -/
theorem uniform_stationary [Nonempty S] (hcol : ∀ j, ∑ i, P i j = 1) :
    IsStationary P fun _ ↦ 1 / (Fintype.card S : ℝ) := by
  have hc : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun _ ↦ by positivity, ?_⟩, ?_⟩
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hc]
  · funext j
    rw [vecMul_apply, ← mul_sum, hcol, mul_one]

/-! ### The examples of the notebooks -/

/-- A matrix with positive entries is primitive. -/
lemma isPrimitive_of_pos (h : ∀ i j, 0 < P i j) : P.IsPrimitive :=
  ⟨fun i j ↦ (h i j).le, 1, one_pos, by simpa using h⟩

/-- **Example 1.** The chain with rows `(0.6, 0.4)` and `(0.2, 0.8)` has exactly one stationary
distribution, `(1/3, 2/3)`, and converges to it from any start. -/
theorem example_one :
    (∀ π, IsStationary !![0.6, 0.4; 0.2, 0.8] π ↔ π = ![1 / 3, 2 / 3]) ∧
      ∀ μ ∈ distributions (Fin 2),
        Tendsto (fun n ↦ μ ᵥ* !![0.6, 0.4; 0.2, 0.8] ^ n) atTop (𝓝 ![1 / 3, 2 / 3]) := by
  set P : Matrix (Fin 2) (Fin 2) ℝ := !![0.6, 0.4; 0.2, 0.8] with hPdef
  have hpos : ∀ i j, 0 < P i j := by
    simp only [Fin.forall_fin_two, hPdef]; norm_num
  have hP : P ∈ rowStochastic ℝ (Fin 2) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ (hpos i j).le, by simp only [Fin.forall_fin_two, Fin.sum_univ_two, hPdef]; norm_num⟩
  have hprim := isPrimitive_of_pos hpos
  have hst : IsStationary P ![1 / 3, 2 / 3] := by
    refine ⟨⟨by simp only [Fin.forall_fin_two]; norm_num, by rw [Fin.sum_univ_two]; norm_num⟩, ?_⟩
    funext j
    rw [vecMul_apply, Fin.sum_univ_two]
    revert j
    simp only [Fin.forall_fin_two, hPdef]
    norm_num
  exact ⟨fun π ↦ ⟨fun h ↦ stationary_unique hP hprim.isIrreducible hst h, fun h ↦ h ▸ hst⟩,
    fun μ hμ ↦ tendsto_pow hP hprim hst hμ⟩

/-- **Example 2.** The chain with rows `(0.6, 0.4, 0)`, `(0.2, 0.8, 0)` and `(0, 0, 1)` has two
absorbing classes. Its stationary distributions are exactly the mixtures of `(1/3, 2/3, 0)` and
`(0, 0, 1)`, the two that the notebook finds. -/
theorem example_two (π : Fin 3 → ℝ) :
    IsStationary !![0.6, 0.4, 0; 0.2, 0.8, 0; 0, 0, 1] π ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ π = t • ![1 / 3, 2 / 3, 0] + (1 - t) • ![0, 0, 1] := by
  have hinv : π ᵥ* !![0.6, 0.4, 0; 0.2, 0.8, 0; 0, 0, 1] = π ↔ π 1 = 2 * π 0 := by
    rw [funext_iff]
    simp only [vecMul_apply, Fin.forall_fin_succ, Fin.sum_univ_three]
    norm_num
    constructor
    · rintro ⟨h, -⟩; linarith
    · intro h; constructor <;> linarith
  constructor
  · rintro ⟨⟨h0, h1⟩, h⟩
    rw [hinv] at h
    rw [Fin.sum_univ_three] at h1
    refine ⟨3 * π 0, by linarith [h0 0], by linarith [h0 2], ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨⟨fun i ↦ ?_, ?_⟩, hinv.mpr ?_⟩
    · fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_three]; simp; ring
    · simp; ring

/-- **The three-state chain** of `markov_chain_and_ifs.ipynb`, with `1/2` on the diagonal and
`1/4` elsewhere, has the uniform distribution as its only stationary distribution, and converges
to it from any start. -/
theorem three_state :
    (∀ π, IsStationary !![1 / 2, 1 / 4, 1 / 4; 1 / 4, 1 / 2, 1 / 4; 1 / 4, 1 / 4, 1 / 2] π ↔
        π = fun _ ↦ 1 / 3) ∧
      ∀ μ ∈ distributions (Fin 3), Tendsto
        (fun n ↦ μ ᵥ* !![1 / 2, 1 / 4, 1 / 4; 1 / 4, 1 / 2, 1 / 4; 1 / 4, 1 / 4, 1 / 2] ^ n) atTop
        (𝓝 fun _ ↦ 1 / 3) := by
  set P : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1 / 2, 1 / 4, 1 / 4; 1 / 4, 1 / 2, 1 / 4; 1 / 4, 1 / 4, 1 / 2] with hPdef
  have hpos : ∀ i j, 0 < P i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [hPdef]
  have hP : P ∈ rowStochastic ℝ (Fin 3) := mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ (hpos i j).le, fun i ↦ by
      rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [hPdef]⟩
  have hprim := isPrimitive_of_pos hpos
  have hst : IsStationary P fun _ ↦ 1 / 3 := by
    have h := uniform_stationary (P := P) fun j ↦ by
      rw [Fin.sum_univ_three]; fin_cases j <;> norm_num [hPdef]
    simpa using h
  exact ⟨fun π ↦ ⟨fun h ↦ stationary_unique hP hprim.isIrreducible hst h, fun h ↦ h ▸ hst⟩,
    fun μ hμ ↦ tendsto_pow hP hprim hst hμ⟩

end Stationary
