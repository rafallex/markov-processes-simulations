/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# Pólya's theorem on random walks

A simple random walk on the grid `ℤ^d` starts at the origin and at each step moves to one of the
`2d` neighbours, each with probability `1/(2d)`. Pólya (1921) proved that it returns to the origin
with probability `1` for `d = 1` and `d = 2`, but not for `d ≥ 3`. This is the result that
`notebooks/random_walks_recurrence.ipynb` checks by simulation.

* `polya`: for `d ≥ 1`, the walk returns with probability `1` if and only if `d ≤ 2`;
* `visits_infinitely_often`: for `d ≤ 2` it even returns infinitely often;
* `prob_return_le`: for `d ≥ 3` it returns with probability at most `√(40/41) < 1`;
* `one_div_le_prob_return`: in every dimension it returns with probability at least `1/(2d)`,
  since the second step undoes the first one with that probability.

**Recurrence.** Let `p n` be the probability of being at the origin at time `n`, and `r N` the
probability of no return within `N` steps. Every path has at most one *last* visit before time
`N`, so `r N · (p 0 + ⋯ + p N) ≤ 1` (`noReturn_mul_sum_le`). For `d = 1`, `p (2n)` is
`C(2n, n)/4^n`; for `d = 2` it is the square of that, because the coordinates `x + y` and `x - y`
are independent one-dimensional walks. Both are at least `1/(4n)`, so the sum diverges and
`r N → 0`.

**Transience.** The function `1/√(|x|² + 40)` never increases on average along the walk when
`d ≥ 3` (`sum_potential_le`). It is smaller at the neighbours of the origin than at the origin,
which bounds the probability of ever getting back. This needs no Fourier analysis and no
estimate of `p n`.
-/

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace Polya

/-! ### The walk -/

/-- A step on `ℤ^d`: a coordinate, and a direction (`true` is `+1`). -/
abbrev Step (d : ℕ) := Fin d × Bool

variable {d : ℕ}

/-- `+1` or `-1`. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The step as a vector: `±1` in one coordinate and `0` elsewhere. -/
def vec (s : Step d) : Fin d → ℤ := Pi.single s.1 (sgn s.2)

/-- The position after `n` steps, starting at the origin. -/
def walk (ω : ℕ → Step d) (n : ℕ) : Fin d → ℤ := ∑ k ∈ range n, vec (ω k)

/-- The walk is back at the origin at some time `m ≥ 1`. -/
def Returns (ω : ℕ → Step d) : Prop := ∃ m, 1 ≤ m ∧ walk ω m = 0

lemma walk_add (ω : ℕ → Step d) (n m : ℕ) :
    walk ω (n + m) = walk ω n + walk (fun k ↦ ω (n + k)) m := sum_range_add _ n m

/-- The position after `m` steps of a finite list of `N` steps. -/
def walkW {N : ℕ} (w : Fin N → Step d) (m : ℕ) : Fin d → ℤ :=
  ∑ i : Fin N, if (i : ℕ) < m then vec (w i) else 0

lemma walk_eq_walkW (ω : ℕ → Step d) {m N : ℕ} (h : m ≤ N) :
    walk ω m = walkW (fun i : Fin N ↦ ω i) m := by
  unfold walk walkW
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < m then vec (ω k) else 0) N, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range]
  omega

lemma walkW_zero {N : ℕ} (w : Fin N → Step d) : walkW w 0 = 0 := by simp [walkW]

lemma walkW_self {N : ℕ} (w : Fin N → Step d) : walkW w N = ∑ i, vec (w i) :=
  sum_congr rfl fun i _ ↦ ite_eq_left i.isLt

lemma walkW_cons {N : ℕ} (s : Step d) (w : Fin N → Step d) (m : ℕ) :
    walkW (Fin.cons s w : Fin (N + 1) → Step d) (m + 1) = vec s + walkW w m := by
  unfold walkW
  rw [Fin.sum_univ_succ]
  simp

/-! ### Random steps, and counting -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : ℕ → Ω → Step d}

/-- The steps are independent and uniform on the `2d` directions. -/
structure UniformSteps (J : ℕ → Ω → Step d) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (J t)
  indep : iIndepFun J μ
  uniform : ∀ t s, μ.real {ω | J t ω = s} = 1 / (2 * (d : ℝ))

open Classical in
/-- The fraction of the `(2d)^N` lists of `N` steps that lie in `A`. -/
noncomputable def freq (N : ℕ) (A : Set (Fin N → Step d)) : ℝ :=
  #{w | w ∈ A} / (2 * (d : ℝ)) ^ N

lemma freq_eq_card (N : ℕ) (A : Set (Fin N → Step d)) [DecidablePred (· ∈ A)] :
    freq N A = #{w | w ∈ A} / (2 * (d : ℝ)) ^ N := by
  unfold freq; congr!

lemma freq_nonneg (N : ℕ) (A : Set (Fin N → Step d)) : 0 ≤ freq N A := by
  unfold freq; positivity

lemma freq_mono {N : ℕ} {A B : Set (Fin N → Step d)} (h : A ⊆ B) : freq N A ≤ freq N B := by
  classical
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun w hw ↦ by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact h hw

lemma freq_le_one (N : ℕ) (A : Set (Fin N → Step d)) : freq N A ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (by positivity)
  have h := card_le_univ ({w | w ∈ A} : Finset (Fin N → Step d))
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool, mul_comm d 2] at h
  exact_mod_cast h

/-- Splitting off the first step. -/
lemma freq_succ (N : ℕ) (A : Set (Fin (N + 1) → Step d)) :
    freq (N + 1) A = (∑ s, freq N {w | (Fin.cons s w : Fin (N + 1) → Step d) ∈ A}) /
      (2 * (d : ℝ)) := by
  classical
  have key : (#{w : Fin (N + 1) → Step d | w ∈ A} : ℝ) =
      ∑ s, (#{w : Fin N → Step d | (Fin.cons s w : Fin (N + 1) → Step d) ∈ A} : ℝ) := by
    simp only [← sum_boole]
    rw [← (Fin.consEquiv fun _ ↦ Step d).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold freq
  simp only [Set.mem_ofPred_eq]
  rw [key, ← sum_div, pow_succ, div_div]

/-- Two blocks of steps can be counted separately. -/
lemma freq_append (n N : ℕ) (A : Set (Fin n → Step d)) (B : Set (Fin N → Step d)) :
    freq (n + N) {w | (fun i ↦ w (Fin.castAdd N i)) ∈ A ∧ (fun i ↦ w (Fin.natAdd n i)) ∈ B} =
      freq n A * freq N B := by
  classical
  unfold freq
  rw [div_mul_div_comm, ← pow_add, ← Nat.cast_mul, ← card_product]
  congr 2
  refine card_nbij' (fun w ↦ (fun i ↦ w (Fin.castAdd N i), fun i ↦ w (Fin.natAdd n i)))
    (fun q ↦ Fin.append q.1 q.2) ?_ ?_ ?_ ?_
  · intro w hw
    simpa using hw
  · intro q hq
    simpa using hq
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro q _
    simp

section Prob

variable (hJ : UniformSteps J μ)
include hJ

lemma prob_word {N : ℕ} (w : Fin N → Step d) :
    μ.real {ω | (fun i : Fin N ↦ J i ω) = w} = 1 / (2 * (d : ℝ)) ^ N := by
  have hind : iIndepFun (fun i : Fin N ↦ J i) μ := hJ.indep.precomp Fin.val_injective
  have h := hind.measure_inter_preimage_eq_mul univ (sets := fun i ↦ {w i})
    fun i _ ↦ measurableSet_singleton _
  have hs : {ω | (fun i : Fin N ↦ J i ω) = w} =
      ⋂ i ∈ (univ : Finset (Fin N)), J i ⁻¹' {w i} := by
    ext ω; simp [funext_iff]
  rw [measureReal_def, hs, h, ENNReal.toReal_prod]
  have : ∀ i ∈ (univ : Finset (Fin N)), (μ (J i ⁻¹' {w i})).toReal = 1 / (2 * (d : ℝ)) :=
    fun i _ ↦ hJ.uniform i (w i)
  rw [prod_congr rfl this, prod_const, card_univ, Fintype.card_fin, one_div_pow]

lemma measurable_prefix (N : ℕ) : Measurable fun ω ↦ (fun i : Fin N ↦ J i ω) :=
  Measurable.of_eval fun i ↦ hJ.measurable i

/-- The probability of an event about the first `N` steps is the fraction of lists in it. -/
theorem prob_prefix [IsProbabilityMeasure μ] {N : ℕ} (A : Set (Fin N → Step d)) :
    μ.real {ω | (fun i : Fin N ↦ J i ω) ∈ A} = freq N A := by
  classical
  have hs : {ω | (fun i : Fin N ↦ J i ω) ∈ A} =
      ⋃ w ∈ ({w | w ∈ A} : Finset (Fin N → Step d)), {ω | (fun i : Fin N ↦ J i ω) = w} := by
    ext ω; simp
  rw [hs, measureReal_biUnion_finset, sum_congr rfl fun w _ ↦ prob_word hJ w, sum_const,
    nsmul_eq_mul, mul_one_div, freq]
  · intro w _ w' _ hne
    exact Set.disjoint_left.mpr fun ω h h' ↦ hne (h.symm.trans h')
  · exact fun w _ ↦ measurable_prefix hJ N (measurableSet_singleton w)

/-- Events about the first `n` steps and about the next `N` steps are independent. -/
theorem prob_blocks [IsProbabilityMeasure μ] {n N : ℕ} (A : Set (Fin n → Step d))
    (B : Set (Fin N → Step d)) :
    μ.real {ω | (fun i : Fin n ↦ J i ω) ∈ A ∧ (fun i : Fin N ↦ J (n + i) ω) ∈ B} =
      freq n A * freq N B := by
  rw [← freq_append, ← prob_prefix hJ]
  rfl

end Prob

/-! ### Recurrence: counting the last visit -/

/-- The probability of being at the origin at time `n`. -/
noncomputable def pOrigin (d n : ℕ) : ℝ := freq (d := d) n {w | walkW w n = 0}

/-- The probability of no return within `N` steps. -/
noncomputable def noReturn (d N : ℕ) : ℝ :=
  freq (d := d) N {w | ∀ m, 1 ≤ m → m ≤ N → walkW w m ≠ 0}

section Recurrence

variable (hJ : UniformSteps J μ) [IsProbabilityMeasure μ]
include hJ

/-- At the origin at time `n`, and not again in the next `N` steps. -/
lemma prob_last_visit (n N : ℕ) :
    μ.real {ω | walk (fun t ↦ J t ω) n = 0 ∧
      ∀ m, 1 ≤ m → m ≤ N → walk (fun t ↦ J t ω) (n + m) ≠ 0} = pOrigin d n * noReturn d N := by
  rw [pOrigin, noReturn, ← prob_blocks hJ]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [← walk_eq_walkW (fun t ↦ J t ω) le_rfl]
  refine and_congr_right fun h0 ↦ forall_congr' fun m ↦ forall_congr' fun _ ↦
    forall_congr' fun hm ↦ ?_
  rw [walk_add, h0, zero_add, walk_eq_walkW (fun k ↦ J (n + k) ω) hm]

/-- **At most one last visit.** `r N · (p 0 + ⋯ + p N) ≤ 1`. -/
theorem noReturn_mul_sum_le (N : ℕ) :
    noReturn d N * ∑ n ∈ range (N + 1), pOrigin d n ≤ 1 := by
  let F : ℕ → Set Ω := fun n ↦ {ω | walk (fun t ↦ J t ω) n = 0 ∧
    ∀ m, 1 ≤ m → m ≤ N → walk (fun t ↦ J t ω) (n + m) ≠ 0}
  have hF : ∀ n, MeasurableSet (F n) := fun n ↦ by
    have h : F n = (fun ω ↦ (fun i : Fin (n + N) ↦ J i ω)) ⁻¹'
        {w | walkW w n = 0 ∧ ∀ m, 1 ≤ m → m ≤ N → walkW w (n + m) ≠ 0} := by
      ext ω
      simp only [F, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [← walk_eq_walkW (fun t ↦ J t ω) (Nat.le_add_right n N)]
      refine and_congr_right fun _ ↦ forall_congr' fun m ↦ forall_congr' fun _ ↦
        forall_congr' fun hm ↦ ?_
      rw [← walk_eq_walkW (fun t ↦ J t ω) (Nat.add_le_add_left hm n)]
    rw [h]
    exact measurable_prefix hJ _ (Set.toFinite _).measurableSet
  have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) F := by
    have key : ∀ a b, a < b → b ≤ N → Disjoint (F a) (F b) := fun a b hab hb ↦
      Set.disjoint_left.mpr fun ω ha hb' ↦ ha.2 (b - a) (by omega) (by omega) (by
        rw [show a + (b - a) = b by omega]; exact hb'.1)
    intro a ha b hb hne
    rw [mem_coe, mem_range] at ha hb
    rcases lt_or_gt_of_ne hne with h | h
    · exact key a b h (by omega)
    · exact (key b a h (by omega)).symm
  rw [mul_comm, sum_mul]
  calc ∑ n ∈ range (N + 1), pOrigin d n * noReturn d N
      = ∑ n ∈ range (N + 1), μ.real (F n) :=
        sum_congr rfl fun n _ ↦ (prob_last_visit hJ n N).symm
    _ = μ.real (⋃ n ∈ range (N + 1), F n) :=
        (measureReal_biUnion_finset hdisj fun n _ ↦ hF n).symm
    _ ≤ 1 := measureReal_le_one

/-- If `p (2n) ≥ 1/(4n)`, the probability of no return within `N` steps gets arbitrarily
small. -/
lemma exists_noReturn_lt (hp : ∀ n : ℕ, 1 ≤ n → 1 / (4 * (n : ℝ)) ≤ pOrigin d (2 * n : ℕ)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, noReturn d N < ε := by
  obtain ⟨M, hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (4 / ε)).exists
  refine ⟨2 * M, ?_⟩
  have h1 := noReturn_mul_sum_le hJ (2 * M)
  have h2 : ∑ i ∈ range M, pOrigin d (2 * (i + 1)) ≤ ∑ n ∈ range (2 * M + 1), pOrigin d n := by
    rw [← sum_image (f := pOrigin d) (g := fun i ↦ 2 * (i + 1)) fun a _ b _ h ↦ by
      have h' : 2 * (a + 1) = 2 * (b + 1) := h
      omega]
    refine sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun n _ _ ↦ freq_nonneg _ _
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
    rw [mem_range] at hi ⊢
    omega
  have h3 : (1 / 4) * ∑ i ∈ range M, 1 / ((i : ℝ) + 1) ≤
      ∑ i ∈ range M, pOrigin d (2 * (i + 1)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ le_trans (le_of_eq ?_) (hp (i + 1) (by omega))
    push_cast
    field_simp
  have h4 : 1 / ε < ∑ n ∈ range (2 * M + 1), pOrigin d n := by
    have : 4 / ε = 4 * (1 / ε) := by ring
    linarith
  by_contra h
  have h5 := mul_lt_mul_of_pos_left h4 hε
  rw [mul_one_div_cancel hε.ne'] at h5
  have h6 := mul_le_mul_of_nonneg_right (not_lt.mp h) (sum_nonneg fun n _ ↦ freq_nonneg _ _ :
    0 ≤ ∑ n ∈ range (2 * M + 1), pOrigin d n)
  linarith

/-- Almost surely, every visit to the origin is followed by another one. -/
lemma ae_next_visit (hp : ∀ n : ℕ, 1 ≤ n → 1 / (4 * (n : ℝ)) ≤ pOrigin d (2 * n)) :
    ∀ᵐ ω ∂μ, ∀ n, walk (fun t ↦ J t ω) n = 0 →
      ∃ m, 1 ≤ m ∧ walk (fun t ↦ J t ω) (n + m) = 0 := by
  rw [ae_all_iff]
  intro n
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) measureReal_nonneg
  obtain ⟨N, hN⟩ := exists_noReturn_lt hJ hp hε
  rw [zero_add]
  refine lt_of_le_of_lt ?_ hN
  calc _ ≤ μ.real {ω | walk (fun t ↦ J t ω) n = 0 ∧
        ∀ m, 1 ≤ m → m ≤ N → walk (fun t ↦ J t ω) (n + m) ≠ 0} :=
        measureReal_mono fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hω ⊢
          exact ⟨hω.1, fun m h1 _ ↦ hω.2 m h1⟩
    _ = pOrigin d n * noReturn d N := prob_last_visit hJ n N
    _ ≤ 1 * noReturn d N := mul_le_mul_of_nonneg_right (freq_le_one _ _) (freq_nonneg _ _)
    _ = noReturn d N := one_mul _

end Recurrence

/-! ### Dimensions 1 and 2 -/

/-- The number of `±1` lists of length `2n` with sum `0` is the central binomial coefficient. -/
lemma card_balanced (n : ℕ) :
    #{b : Fin (2 * n) → Bool | ∑ i, sgn (b i) = 0} = n.centralBinom := by
  have hsum : ∀ b : Fin (2 * n) → Bool,
      ∑ i, sgn (b i) = 2 * (#{i | b i = true} : ℤ) - 2 * n := fun b ↦ by
    have h : ∀ i, sgn (b i) = 2 * (if b i = true then 1 else 0) - 1 := fun i ↦ by
      unfold sgn; split_ifs <;> norm_num
    rw [sum_congr rfl fun i _ ↦ h i, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      Fintype.card_fin]
    simp
  have hc : n.centralBinom = #(powersetCard n (univ : Finset (Fin (2 * n)))) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.centralBinom]
  rw [hc]
  refine card_nbij' (fun b ↦ ({i | b i = true} : Finset _)) (fun s i ↦ decide (i ∈ s))
    ?_ ?_ ?_ ?_
  · intro b hb
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hsum] at hb
    simp only [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, by omega⟩
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hsum, decide_eq_true_eq]
    rw [filter_mem_eq_inter, univ_inter, hs.2]
    ring
  · intro b _
    funext i
    simp
  · intro s _
    ext i
    simp

/-- `C(2n, n)² · 4n ≥ 16^n`. -/
lemma sixteen_pow_le {n : ℕ} (hn : 1 ≤ n) :
    (16 : ℝ) ^ n ≤ (n.centralBinom : ℝ) ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
        2 * (2 * n + 1) * (n.centralBinom : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hc : ((n + 1).centralBinom : ℝ) = 2 * (2 * n + 1) * (n.centralBinom : ℝ) / (n + 1) := by
      rw [eq_div_iff (by positivity)]; linarith
    have e : ((n + 1).centralBinom : ℝ) ^ 2 * (4 * ((n + 1 : ℕ) : ℝ)) =
        (n.centralBinom : ℝ) ^ 2 * (16 * (2 * n + 1) ^ 2 / (n + 1)) := by
      rw [hc]; push_cast; field_simp; ring
    have h2 : 16 * (4 * (n : ℝ)) ≤ 16 * (2 * n + 1) ^ 2 / (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    calc (16 : ℝ) ^ (n + 1) = 16 ^ n * 16 := pow_succ _ _
      _ ≤ (n.centralBinom : ℝ) ^ 2 * (4 * n) * 16 := mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (n.centralBinom : ℝ) ^ 2 * (16 * (4 * n)) := by ring
      _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `C(2n, n)/4^n` is at least `1/(2√n)`; in squared form. -/
lemma one_div_le_sq {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (n : ℝ)) ≤ ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sixteen_pow_le hn
  have e : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, e, div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

/-- In dimension 1, `p (2n) = C(2n, n)/4^n`. -/
lemma pOrigin_one (n : ℕ) : pOrigin 1 (2 * n) = (n.centralBinom : ℝ) / 4 ^ n := by
  classical
  unfold pOrigin
  have hc : #{w : Fin (2 * n) → Step 1 | w ∈ {w | walkW w (2 * n) = 0}} = n.centralBinom := by
    rw [← card_balanced]
    have hiff : ∀ w : Fin (2 * n) → Step 1,
        walkW w (2 * n) = 0 ↔ ∑ i, sgn (w i).2 = 0 := fun w ↦ by
      have hv : ∀ s : Step 1, vec s 0 = sgn s.2 := fun s ↦ by
        unfold vec; rw [Subsingleton.elim s.1 0, Pi.single_eq_same]
      rw [walkW_self, funext_iff, Fin.forall_fin_one, Finset.sum_apply]
      simp only [hv, Pi.zero_apply]
    refine card_nbij' (fun w i ↦ (w i).2) (fun b i ↦ (0, b i)) ?_ ?_ ?_ ?_
    · intro w hw; simpa [hiff] using hw
    · intro b hb; simpa [hiff] using hb
    · intro w _; funext i; exact Prod.ext (Subsingleton.elim _ _) rfl
    · intro b _; rfl
  rw [freq_eq_card, hc, pow_mul]
  norm_num

/-- In dimension 2, `p (2n) = (C(2n, n)/4^n)²`: the coordinates `x + y` and `x - y` are two
independent one-dimensional walks. -/
lemma pOrigin_two (n : ℕ) : pOrigin 2 (2 * n) = ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 := by
  classical
  unfold pOrigin
  -- The step of `x + y` is `s.2`, and that of `x - y` is `s.2` or its opposite.
  let β : Step 2 → Bool := fun s ↦ if s.1 = 0 then s.2 else !s.2
  have hc : #{w : Fin (2 * n) → Step 2 | w ∈ {w | walkW w (2 * n) = 0}} =
      n.centralBinom * n.centralBinom := by
    rw [← card_balanced, ← card_product]
    have hv : ∀ s : Step 2, vec s 0 + vec s 1 = sgn s.2 ∧ vec s 0 - vec s 1 = sgn (β s) := by
      decide
    have hiff : ∀ w : Fin (2 * n) → Step 2, walkW w (2 * n) = 0 ↔
        ∑ i, sgn (w i).2 = 0 ∧ ∑ i, sgn (β (w i)) = 0 := fun w ↦ by
      rw [walkW_self, funext_iff, Fin.forall_fin_two, Finset.sum_apply, Finset.sum_apply,
        ← sum_congr rfl fun i _ ↦ (hv (w i)).1, ← sum_congr rfl fun i _ ↦ (hv (w i)).2,
        sum_add_distrib, sum_sub_distrib]
      simp only [Pi.zero_apply]
      omega
    refine card_nbij' (fun w ↦ (fun i ↦ (w i).2, fun i ↦ β (w i)))
      (fun q i ↦ (if q.1 i = q.2 i then 0 else 1, q.1 i)) ?_ ?_ ?_ ?_
    · intro w hw
      simpa [hiff] using hw
    · intro q hq
      have hβ : ∀ a b : Bool, β (if a = b then 0 else 1, a) = b := by decide
      simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
        Set.mem_ofPred_eq] at hq
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hiff, hβ]
      exact hq
    · intro w _
      funext i
      have : ∀ s : Step 2, ((if s.2 = β s then 0 else 1, s.2) : Step 2) = s := by decide
      exact this (w i)
    · intro q _
      have hβ : ∀ a b : Bool, β (if a = b then 0 else 1, a) = b := by decide
      exact Prod.ext rfl (funext fun i ↦ hβ _ _)
  rw [freq_eq_card, hc, pow_mul]
  have e : ((4 : ℝ) ^ n) ^ 2 = 16 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, e]
  push_cast
  norm_num
  ring

lemma one_div_le_pOrigin (hd : d = 1 ∨ d = 2) (n : ℕ) (hn : 1 ≤ n) :
    1 / (4 * (n : ℝ)) ≤ pOrigin d (2 * n) := by
  have h := one_div_le_sq hn
  rcases hd with rfl | rfl
  · -- `x² ≤ x` for a probability `x`.
    have h1 : pOrigin 1 (2 * n) ≤ 1 := freq_le_one _ _
    have h0 : 0 ≤ pOrigin 1 (2 * n) := freq_nonneg _ _
    rw [← pOrigin_one] at h
    nlinarith
  · rwa [pOrigin_two]

/-- **Infinitely many returns.** In dimensions 1 and 2, the walk is at the origin infinitely
often, with probability 1. -/
theorem visits_infinitely_often (hJ : UniformSteps J μ) [IsProbabilityMeasure μ]
    (hd : d = 1 ∨ d = 2) : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, walk (fun t ↦ J t ω) n = 0 := by
  filter_upwards [ae_next_visit hJ (one_div_le_pOrigin hd)] with ω hω
  rw [frequently_atTop]
  intro a
  induction a with
  | zero => exact ⟨0, le_rfl, by simp [walk]⟩
  | succ a ih =>
    obtain ⟨b, hb, h0⟩ := ih
    obtain ⟨m, hm, h1⟩ := hω b h0
    exact ⟨b + m, by omega, h1⟩

/-- In dimensions 1 and 2, the walk returns with probability 1. -/
theorem ae_returns (hJ : UniformSteps J μ) [IsProbabilityMeasure μ] (hd : d = 1 ∨ d = 2) :
    ∀ᵐ ω ∂μ, Returns fun t ↦ J t ω := by
  filter_upwards [ae_next_visit hJ (one_div_le_pOrigin hd)] with ω hω
  obtain ⟨m, hm, h⟩ := hω 0 (by simp [walk])
  exact ⟨m, hm, by rwa [zero_add] at h⟩

/-! ### Transience: a potential function -/

/-- `|x|²`. -/
def normSq (x : Fin d → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2

/-- The potential `1/√(|x|² + 40)`. -/
noncomputable def potential (x : Fin d → ℤ) : ℝ := 1 / Real.sqrt (normSq x + 40)

lemma normSq_nonneg (x : Fin d → ℤ) : 0 ≤ normSq x := sum_nonneg fun _ _ ↦ sq_nonneg _

lemma normSq_add_vec (x : Fin d → ℤ) (s : Step d) :
    normSq (x + vec s) = normSq x + 1 + 2 * (sgn s.2 : ℝ) * x s.1 := by
  have hs : (sgn s.2 : ℝ) ^ 2 = 1 := by unfold sgn; split_ifs <;> norm_num
  have h : ∀ i, (((x + vec s) i : ℤ) : ℝ) ^ 2 = (x i : ℝ) ^ 2 +
      if i = s.1 then 1 + 2 * (sgn s.2 : ℝ) * x s.1 else 0 := fun i ↦ by
    unfold vec
    rw [Pi.add_apply, Pi.single_apply]
    split_ifs with hi
    · subst hi; push_cast; linear_combination hs
    · simp
  unfold normSq
  rw [sum_congr rfl fun i _ ↦ h i, sum_add_distrib, sum_ite_eq' univ s.1]
  simp only [mem_univ, ite_true]
  ring

/-- For `|w| ≤ 1/2`, `1/√(1 + w) ≤ 1 - w/2 + 3w²/8 - 5w³/16 + w⁴`. -/
lemma one_div_sqrt_one_add_le {w : ℝ} (h1 : -(1 / 2) ≤ w) (h2 : w ≤ 1 / 2) :
    1 / Real.sqrt (1 + w) ≤ 1 - w / 2 + 3 / 8 * w ^ 2 - 5 / 16 * w ^ 3 + w ^ 4 := by
  set P := 1 - w / 2 + 3 / 8 * w ^ 2 - 5 / 16 * w ^ 3 + w ^ 4 with hP
  have hw : 0 < 1 + w := by linarith
  have hw2 : w ^ 2 ≤ 1 / 4 := by nlinarith
  have hw20 : 0 ≤ w ^ 2 := sq_nonneg w
  have hP0 : 0 < P := by
    have : w ^ 3 ≤ 1 / 8 := by nlinarith
    have : 0 ≤ w ^ 4 := by positivity
    rw [hP]; linarith
  -- `(1 + w) P² - 1 = w⁴ q(w)` with `q > 0`.
  have hq : 0 ≤ w ^ 5 + 3 / 8 * w ^ 4 + 57 / 256 * w ^ 3 - 99 / 256 * w ^ 2 + 39 / 32 * w +
      93 / 64 := by
    have h3 : -(1 / 8) ≤ w ^ 3 := by nlinarith
    have h4 : 0 ≤ w ^ 4 := by positivity
    have h5 : -(1 / 32) ≤ w ^ 5 := by nlinarith
    linarith
  have key : 1 ≤ (1 + w) * P ^ 2 := by
    have e : (1 + w) * P ^ 2 = 1 + w ^ 4 * (w ^ 5 + 3 / 8 * w ^ 4 + 57 / 256 * w ^ 3 -
        99 / 256 * w ^ 2 + 39 / 32 * w + 93 / 64) := by rw [hP]; ring
    rw [e]
    linarith [mul_nonneg (by positivity : 0 ≤ w ^ 4) hq]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hw)]
  have h : 1 ≤ Real.sqrt ((1 + w) * P ^ 2) := Real.one_le_sqrt.mpr key
  rwa [Real.sqrt_mul hw.le, Real.sqrt_sq hP0.le, mul_comm] at h

/-- The two steps along one coordinate, where `S = |x|² + 40` and `x` is that coordinate. -/
lemma two_steps_le {S x : ℝ} (hS : x ^ 2 + 40 ≤ S) :
    1 / Real.sqrt (S + 1 + 2 * x) + 1 / Real.sqrt (S + 1 - 2 * x) ≤
      1 / Real.sqrt S * (2 - 1 / S + 3 * x ^ 2 / S ^ 2 + 40 / S ^ 2) := by
  have hS40 : 40 ≤ S := by nlinarith [sq_nonneg x]
  have hS0 : 0 < S := by linarith
  have one : ∀ y : ℝ, y ^ 2 = x ^ 2 → 1 / Real.sqrt (S + 1 + 2 * y) ≤ 1 / Real.sqrt S *
      (1 - (1 + 2 * y) / S / 2 + 3 / 8 * ((1 + 2 * y) / S) ^ 2 -
        5 / 16 * ((1 + 2 * y) / S) ^ 3 + ((1 + 2 * y) / S) ^ 4) := fun y hy ↦ by
    have e : S + 1 + 2 * y = S * (1 + (1 + 2 * y) / S) := by field_simp; ring
    rw [e, Real.sqrt_mul hS0.le, ← one_div_mul_one_div]
    refine mul_le_mul_of_nonneg_left (one_div_sqrt_one_add_le ?_ ?_) (by positivity)
    · rw [le_div_iff₀ hS0]; nlinarith [sq_nonneg (y + 2)]
    · rw [div_le_iff₀ hS0]; nlinarith [sq_nonneg (y - 2)]
  have h1 := one x rfl
  have h2 := one (-x) (neg_sq x)
  rw [show S + 1 + 2 * -x = S + 1 - 2 * x by ring] at h2
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hX : 0 ≤ x ^ 2 := sq_nonneg x
  have h3 : 0 ≤ (5 / 8 + 15 / 2 * x ^ 2) / S ^ 3 := by positivity
  have h4 : (3 / 4) / S ^ 2 + (2 + 48 * x ^ 2 + 32 * x ^ 4) / S ^ 4 ≤ 40 / S ^ 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hX4 : x ^ 4 ≤ (S - 40) ^ 2 := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ hX (by linarith) 2
    have h5 : 2 + 48 * x ^ 2 + 32 * x ^ 4 ≤ (40 - 3 / 4) * S ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ S ^ 2 * S ^ 2)
    nlinarith
  have e : (1 - (1 + 2 * x) / S / 2 + 3 / 8 * ((1 + 2 * x) / S) ^ 2 -
        5 / 16 * ((1 + 2 * x) / S) ^ 3 + ((1 + 2 * x) / S) ^ 4) +
      (1 - (1 + 2 * -x) / S / 2 + 3 / 8 * ((1 + 2 * -x) / S) ^ 2 -
        5 / 16 * ((1 + 2 * -x) / S) ^ 3 + ((1 + 2 * -x) / S) ^ 4) =
      2 - 1 / S + 3 * x ^ 2 / S ^ 2 - (5 / 8 + 15 / 2 * x ^ 2) / S ^ 3 +
        ((3 / 4) / S ^ 2 + (2 + 48 * x ^ 2 + 32 * x ^ 4) / S ^ 4) := by
    field_simp; ring
  rw [e]
  linarith

/-- **The potential never increases on average** along the walk when `d ≥ 3`. -/
theorem sum_potential_le (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ∑ s : Step d, potential (x + vec s) ≤ 2 * (d : ℝ) * potential x := by
  set S := normSq x + 40 with hS
  have hN := normSq_nonneg x
  have hS0 : 0 < S := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm : ∀ i : Fin d, ∑ b : Bool, potential (x + vec (i, b)) ≤
      1 / Real.sqrt S * (2 - 1 / S + 3 * (x i : ℝ) ^ 2 / S ^ 2 + 40 / S ^ 2) := fun i ↦ by
    have hi : (x i : ℝ) ^ 2 + 40 ≤ S := by
      have := single_le_sum (f := fun i ↦ (x i : ℝ) ^ 2) (fun i _ ↦ sq_nonneg _) (mem_univ i)
      rw [hS]; unfold normSq; linarith
    refine le_trans (le_of_eq ?_) (two_steps_le hi)
    rw [Fintype.sum_bool]
    unfold potential
    rw [normSq_add_vec, normSq_add_vec, hS]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
    push_cast
    congr 3 <;> ring
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ ↦ hterm i).trans ?_
  have e : ∑ i : Fin d, 1 / Real.sqrt S * (2 - 1 / S + 3 * (x i : ℝ) ^ 2 / S ^ 2 + 40 / S ^ 2) =
      1 / Real.sqrt S * (2 * d - (d * S - 3 * normSq x - 40 * d) / S ^ 2) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
      Fintype.card_fin, ← sum_div, ← mul_sum]
    unfold normSq
    simp only [nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  have h : 0 ≤ (d * S - 3 * normSq x - 40 * d) / S ^ 2 := by
    refine div_nonneg ?_ (by positivity)
    rw [hS]
    nlinarith
  calc 1 / Real.sqrt S * (2 * d - (d * S - 3 * normSq x - 40 * d) / S ^ 2)
      ≤ 1 / Real.sqrt S * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold potential; ring

lemma potential_zero : potential (0 : Fin d → ℤ) = 1 / Real.sqrt 40 := by
  simp [potential, normSq]

lemma potential_pos (x : Fin d → ℤ) : 0 < potential x := by
  have := normSq_nonneg x
  unfold potential
  positivity

/-- From `x`, the walk reaches the origin within `N` steps with probability at most
`potential x / potential 0`. -/
lemma freq_hit_le (hd : 3 ≤ d) (N : ℕ) : ∀ x : Fin d → ℤ,
    freq N {w | ∃ m ≤ N, x + walkW w m = 0} ≤ Real.sqrt 40 * potential x := by
  have h40 : (0 : ℝ) < Real.sqrt 40 := Real.sqrt_pos.mpr (by norm_num)
  have hzero : ∀ (N : ℕ) (x : Fin d → ℤ), x = 0 →
      freq N {w | ∃ m ≤ N, x + walkW w m = 0} ≤ Real.sqrt 40 * potential x := by
    rintro N x rfl
    rw [potential_zero, mul_one_div_cancel h40.ne']
    exact freq_le_one _ _
  induction N with
  | zero =>
    intro x
    by_cases hx : x = 0
    · exact hzero 0 x hx
    · have : {w : Fin 0 → Step d | ∃ m ≤ 0, x + walkW w m = 0} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨m, hm, h⟩
        rw [Nat.le_zero.mp hm, walkW_zero, add_zero] at h
        exact hx h
      rw [this]
      simpa [freq] using (mul_pos h40 (potential_pos x)).le
  | succ N ih =>
    intro x
    by_cases hx : x = 0
    · exact hzero (N + 1) x hx
    · have hd0 : (0 : ℝ) < 2 * d := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      rw [freq_succ, div_le_iff₀ hd0]
      calc _ ≤ ∑ s : Step d, Real.sqrt 40 * potential (x + vec s) := by
            refine sum_le_sum fun s _ ↦ (freq_mono ?_).trans (ih (x + vec s))
            rintro w ⟨m, hm, h⟩
            rcases Nat.eq_zero_or_pos m with rfl | hm0
            · rw [walkW_zero, add_zero] at h; exact absurd h hx
            · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              rw [walkW_cons, ← add_assoc] at h
              exact ⟨m', by omega, h⟩
        _ ≤ Real.sqrt 40 * (2 * d * potential x) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_potential_le hd x) h40.le
        _ = _ := by ring

/-- For `d ≥ 3`, the walk returns within `N + 1` steps with probability at most `√(40/41)`. -/
lemma freq_return_le (hd : 3 ≤ d) (N : ℕ) :
    freq (d := d) (N + 1) {w | ∃ m, 1 ≤ m ∧ m ≤ N + 1 ∧ walkW w m = 0} ≤
      Real.sqrt (40 / 41) := by
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [freq_succ, div_le_iff₀ hd0]
  have hv : ∀ s : Step d, Real.sqrt 40 * potential (vec s) = Real.sqrt (40 / 41) := fun s ↦ by
    have h := normSq_add_vec (0 : Fin d → ℤ) s
    rw [zero_add] at h
    unfold potential
    rw [h, Real.sqrt_div (by norm_num)]
    simp only [normSq, Pi.zero_apply, Int.cast_zero]
    norm_num
    rfl
  calc _ ≤ ∑ s : Step d, Real.sqrt 40 * potential (vec s) := by
        refine sum_le_sum fun s _ ↦ (freq_mono ?_).trans (freq_hit_le hd N (vec s))
        rintro w ⟨m, h1, hm, h⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [walkW_cons] at h
        exact ⟨m', by omega, h⟩
    _ = _ := by
        rw [sum_congr rfl fun s _ ↦ hv s, sum_const, card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring

section Return

variable (hJ : UniformSteps J μ) [IsProbabilityMeasure μ]
include hJ

lemma prob_return_within (N : ℕ) :
    μ.real {ω | ∃ m, 1 ≤ m ∧ m ≤ N ∧ walk (fun t ↦ J t ω) m = 0} =
      freq (d := d) N {w | ∃ m, 1 ≤ m ∧ m ≤ N ∧ walkW w m = 0} := by
  rw [← prob_prefix hJ]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ and_congr_right fun hm ↦ ?_
  rw [walk_eq_walkW (fun t ↦ J t ω) hm]

/-- **Transience.** For `d ≥ 3` the walk returns with probability at most `√(40/41) < 1`. -/
theorem prob_return_le (hd : 3 ≤ d) :
    μ.real {ω | Returns fun t ↦ J t ω} ≤ Real.sqrt (40 / 41) := by
  let R : ℕ → Set Ω := fun N ↦ {ω | ∃ m, 1 ≤ m ∧ m ≤ N + 1 ∧ walk (fun t ↦ J t ω) m = 0}
  have hR : {ω | Returns fun t ↦ J t ω} = ⋃ N, R N := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, R, Returns]
    constructor
    · rintro ⟨m, h1, h⟩; exact ⟨m, m, h1, by omega, h⟩
    · rintro ⟨N, m, h1, -, h⟩; exact ⟨m, h1, h⟩
  have hmono : Monotone R := fun a b hab ω ⟨m, h1, hm, h⟩ ↦ ⟨m, h1, by omega, h⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  have hle : μ (⋃ N, R N) ≤ ENNReal.ofReal (Real.sqrt (40 / 41)) :=
    le_of_tendsto' hlim fun N ↦ by
      simp only [Function.comp_apply]
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show μ.real (R N) = _ from prob_return_within hJ (N + 1)]
      exact freq_return_le hd N
  rw [hR, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hle

/-- In every dimension the walk returns with probability at least `1/(2d)`: that is the
probability that the second step undoes the first one. -/
theorem one_div_le_prob_return (hd : 1 ≤ d) :
    1 / (2 * (d : ℝ)) ≤ μ.real {ω | Returns fun t ↦ J t ω} := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hv : ∀ s : Step d, vec s + vec (s.1, !s.2) = 0 := fun s ↦ by
    unfold vec
    rw [← Pi.single_add]
    have : sgn s.2 + sgn (!s.2) = 0 := by cases s.2 <;> decide
    rw [this, Pi.single_zero]
  have hcard : 2 * d ≤ #{w : Fin 2 → Step d |
      w ∈ {w : Fin 2 → Step d | ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ walkW w m = 0}} := by
    have : 2 * d = #(univ : Finset (Step d)) := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
    rw [this]
    refine card_le_card_of_injOn (fun s ↦ ![s, (s.1, !s.2)]) (fun s _ ↦ ?_)
      fun s _ s' _ h ↦ congrFun h 0
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨2, by norm_num, le_rfl, ?_⟩
    rw [walkW_self, Fin.sum_univ_two]
    exact hv s
  calc 1 / (2 * (d : ℝ)) = 2 * d / (2 * (d : ℝ)) ^ 2 := by field_simp
    _ ≤ freq (d := d) 2 {w | ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ walkW w m = 0} := by
        unfold freq
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = μ.real {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ∧ walk (fun t ↦ J t ω) m = 0} :=
        (prob_return_within hJ 2).symm
    _ ≤ _ := measureReal_mono (by rintro ω ⟨m, h1, -, h⟩; exact ⟨m, h1, h⟩)

/-- **Pólya's theorem.** The simple random walk on `ℤ^d`, `d ≥ 1`, returns to its starting point
with probability `1` if and only if `d ≤ 2`. -/
theorem polya (hd : 1 ≤ d) : (∀ᵐ ω ∂μ, Returns fun t ↦ J t ω) ↔ d ≤ 2 := by
  constructor
  · intro h
    by_contra hd3
    have h1 : μ.real {ω | Returns fun t ↦ J t ω} = 1 := by
      rw [measureReal_def, (measure_congr (eventuallyEqSet_univ.mpr h)).trans measure_univ,
        ENNReal.toReal_one]
    have h2 := prob_return_le hJ (by omega)
    rw [h1] at h2
    have h3 : Real.sqrt (40 / 41) < 1 := by
      rw [Real.sqrt_lt' one_pos]; norm_num
    linarith
  · intro h
    exact ae_returns hJ (by omega)

end Return

/-! ### The model is not empty -/

/-- Independent uniform steps exist in every dimension `d ≥ 1`. -/
theorem exists_uniformSteps (hd : 1 ≤ d) : ∃ (μ : Measure (ℕ → Step d))
    (_ : IsProbabilityMeasure μ), UniformSteps (fun t ω ↦ ω t) μ := by
  have : Nonempty (Step d) := ⟨(⟨0, hd⟩, true)⟩
  let ν : Measure (Step d) := uniformOn Set.univ
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  refine ⟨Measure.infinitePi fun _ ↦ ν, inferInstance, fun t ↦ measurable_pi_apply t, ?_,
    fun t s ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  · have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) t).measureReal_preimage
      (measurableSet_singleton s).nullMeasurableSet
    change (Measure.infinitePi fun _ : ℕ ↦ ν).real ((fun ω ↦ ω t) ⁻¹' {s}) = _
    rw [h, measureReal_def]
    simp only [ν, uniformOn_univ, Measure.count_singleton, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast
    ring

end Polya
