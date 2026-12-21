/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.ExpectedRank

/-!
# Card shuffling: the top-to-random shuffle

This file proves the claims of `notebooks/card_shuffling.ipynb`. A deck has `N = n + 1` cards.
One shuffle takes the top card and puts it back at a uniformly random position. Let `T` be the
number of shuffles until the card that started at the bottom is itself taken from the top and
reinserted.

* `lintegral_T`: `E[T] = N · H_N`, where `H_N = 1 + 1/2 + ⋯ + 1/N`;
* `deck_uniform_of_T_le`: the deck is *exactly* uniform once `T` has happened:
  `P(deck = σ, T ≤ t) = P(T ≤ t) / N!` for every order `σ`. Stopping times with this property
  are called strong uniform times (Aldous and Diaconis, 1986);
* `abs_prob_deck_sub_le`: so after `t` shuffles the probability of any set of orders is within
  `P(T > t)` of its uniform value;
* `prob_T_gt_le`: `P(T > t) ≤ 2 √N e^{-t/(2N)}`;
* `mixing_time`: hence `N log N + c N` shuffles bring the deck within `2 e^{-c/2}` of uniform.

The random insert positions are any independent uniform random variables on any probability
space (`UniformMoves`); `exists_uniformMoves` shows that they exist.

The proof follows the card `Fin.last n` that starts at the bottom. When it is at position `p`
(`0` is the top), a shuffle lifts it to `p - 1` if the top card lands at position `p` or lower,
which has probability `(N - p)/N`. For `E[T]` we use a function of `p` that drops by exactly `1`
on average (`remaining`), and for the tail one that shrinks by the factor `1 - 1/(2N)`
(`tailWeight`). For uniformity we show that the cards below the marked one are always in a
uniformly random order (`undone_invariant`).
-/

open Finset Equiv MeasureTheory ProbabilityTheory
open scoped Nat ENNReal

namespace CardShuffling

/-! ### The shuffle -/

/-- The order of a deck of `n + 1` cards: `σ i` is the card at position `i`, and position `0` is
the top. -/
abbrev Deck (n : ℕ) := Perm (Fin (n + 1))

variable {n : ℕ}

lemma inv_apply_self (σ : Deck n) (i : Fin (n + 1)) : σ⁻¹ (σ i) = i := σ.symm_apply_apply i

/-- Take the top card and insert it at position `j`. The cards at positions `1, …, j` move up by
one (see `shuffle_self`, `shuffle_of_lt` and `shuffle_of_gt`). -/
def shuffle (j : Fin (n + 1)) (σ : Deck n) : Deck n := σ * j.cycleRange

/-- The old top card is now at position `j`. -/
lemma shuffle_self (j : Fin (n + 1)) (σ : Deck n) : shuffle j σ j = σ 0 := by
  simp [shuffle]

/-- The cards above it moved up by one. -/
lemma shuffle_of_lt {i j : Fin (n + 1)} (h : i < j) (σ : Deck n) :
    shuffle j σ i = σ (i + 1) := by
  simp [shuffle, Fin.cycleRange_of_lt h]

/-- The cards below it stayed where they were. -/
lemma shuffle_of_gt {i j : Fin (n + 1)} (h : j < i) (σ : Deck n) : shuffle j σ i = σ i := by
  simp [shuffle, Fin.cycleRange_of_gt h]

/-- The deck after `t` shuffles with insert positions `ω 0, ω 1, …`, starting in order. -/
def deck (ω : ℕ → Fin (n + 1)) : ℕ → Deck n
  | 0 => 1
  | t + 1 => shuffle (ω t) (deck ω t)

/-- The number of shuffles until the original bottom card is taken from the top and
reinserted (`⊤` if that never happens). -/
noncomputable def T (ω : ℕ → Fin (n + 1)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : deck ω t 0 = Fin.last n), ((t + 1 : ℕ) : ℕ∞)

lemma T_le_iff {ω : ℕ → Fin (n + 1)} {t : ℕ} :
    T ω ≤ t ↔ ∃ s < t, deck ω s 0 = Fin.last n := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have : ((t + 1 : ℕ) : ℕ∞) ≤ T ω := le_iInf₂ fun s hs ↦ by
      have : ¬ s < t := fun hst ↦ hno s hst hs
      exact_mod_cast (show t + 1 ≤ s + 1 by omega)
    have h2 := this.trans h
    have : t + 1 ≤ t := by exact_mod_cast h2
    omega
  · rintro ⟨s, hs, hd⟩
    refine (iInf₂_le s hd).trans ?_
    exact_mod_cast hs

/-! ### The chain of decks, with a flag for `T ≤ t` -/

/-- A deck, and whether the original bottom card has been reinserted. -/
abbrev State (n : ℕ) := Deck n × Bool

/-- One shuffle, updating the flag. -/
def step (x : State n) (j : Fin (n + 1)) : State n :=
  (shuffle j x.1, x.2 || decide (x.1 0 = Fin.last n))

/-- The state after `t` shuffles. -/
def run (ω : ℕ → Fin (n + 1)) : ℕ → State n
  | 0 => (1, false)
  | t + 1 => step (run ω t) (ω t)

lemma run_fst (ω : ℕ → Fin (n + 1)) (t : ℕ) : (run ω t).1 = deck ω t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, step, deck, ih]

lemma run_snd (ω : ℕ → Fin (n + 1)) (t : ℕ) : (run ω t).2 = true ↔ T ω ≤ t := by
  rw [T_le_iff]
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run, step, run_fst, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨s, hs, h⟩ | h)
      · exact ⟨s, by omega, h⟩
      · exact ⟨t, by omega, h⟩
    · rintro ⟨s, hs, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | rfl
      · exact .inl ⟨s, h', h⟩
      · exact .inr h

lemma run_snd_false (ω : ℕ → Fin (n + 1)) (t : ℕ) : (run ω t).2 = false ↔ (t : ℕ∞) < T ω := by
  rw [← not_le, ← run_snd, Bool.not_eq_true]

/-- The first `t` states depend only on the first `t` insert positions. -/
lemma run_congr {ω ω' : ℕ → Fin (n + 1)} {t : ℕ} (h : ∀ s < t, ω s = ω' s) :
    run ω t = run ω' t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, run, ih fun s hs ↦ h s (by omega), h t (Nat.lt_succ_self t)]

/-! ### Random insert positions -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {J : ℕ → Ω → Fin (n + 1)}

/-- The insert positions are independent and uniform on the `n + 1` positions. -/
structure UniformMoves (J : ℕ → Ω → Fin (n + 1)) (μ : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (J t)
  indep : iIndepFun J μ
  uniform : ∀ t j, μ.real {ω | J t ω = j} = 1 / ((n : ℝ) + 1)

/-- The average of `F` over the state after `t` shuffles. -/
noncomputable def ev (J : ℕ → Ω → Fin (n + 1)) (μ : Measure Ω) (t : ℕ) (F : State n → ℝ) : ℝ :=
  ∫ ω, F (run (fun s ↦ J s ω) t) ∂μ

section Average

omit [MeasurableSpace Ω] in
/-- `F (run J t)` as a function of the first `t` insert positions. -/
lemma run_factor (F : State n → ℝ) (t : ℕ) :
    (fun ω ↦ F (run (fun s ↦ J s ω) t)) =
      (fun y : range t → Fin (n + 1) ↦
        F (run (fun s ↦ if h : s ∈ range t then y ⟨s, h⟩ else 0) t)) ∘
        fun ω (s : range t) ↦ J s ω := by
  funext ω
  simp only [Function.comp_apply]
  rw [run_congr fun s hs ↦ ?_]
  rw [dite_eq_left (mem_range.mpr hs)]

variable (hJ : UniformMoves J μ)
include hJ

lemma measurable_run (F : State n → ℝ) (t : ℕ) :
    Measurable fun ω ↦ F (run (fun s ↦ J s ω) t) := by
  rw [run_factor F t]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun s ↦ hJ.measurable s)

variable [IsProbabilityMeasure μ]

lemma integrable_run (F : State n → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ F (run (fun s ↦ J s ω) t)) μ :=
  Integrable.of_bound (measurable_run hJ F t).aestronglyMeasurable (∑ x, |F x|)
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun x ↦ |F x|) (fun _ _ ↦ abs_nonneg _) (mem_univ _))

lemma ev_mono {F G : State n → ℝ} (h : ∀ x, F x ≤ G x) (t : ℕ) : ev J μ t F ≤ ev J μ t G :=
  integral_mono (integrable_run hJ F t) (integrable_run hJ G t) fun _ ↦ h _

omit hJ in
lemma ev_zero (F : State n → ℝ) : ev J μ 0 F = F (1, false) := by
  simp [ev, run]

omit hJ [IsProbabilityMeasure μ] in
lemma ev_mul (c : ℝ) (F : State n → ℝ) (t : ℕ) :
    ev J μ t (fun x ↦ c * F x) = c * ev J μ t F := integral_const_mul _ _

lemma ev_sub (F G : State n → ℝ) (t : ℕ) :
    ev J μ t (fun x ↦ F x - G x) = ev J μ t F - ev J μ t G :=
  integral_sub (integrable_run hJ F t) (integrable_run hJ G t)

lemma ev_add (F G : State n → ℝ) (t : ℕ) :
    ev J μ t (fun x ↦ F x + G x) = ev J μ t F + ev J μ t G :=
  integral_add (integrable_run hJ F t) (integrable_run hJ G t)

lemma ev_sum {ι : Type*} (s : Finset ι) (F : ι → State n → ℝ) (t : ℕ) :
    ev J μ t (fun x ↦ ∑ i ∈ s, F i x) = ∑ i ∈ s, ev J μ t (F i) :=
  integral_finsetSum _ fun i _ ↦ integrable_run hJ (F i) t

/-- **The Markov property.** The next insert position is independent of the past, so averaging
over one more shuffle is averaging over its `n + 1` equally likely outcomes. -/
theorem ev_succ (F : State n → ℝ) (t : ℕ) :
    ev J μ (t + 1) F = ev J μ t fun x ↦ (∑ j, F (step x j)) / (n + 1) := by
  classical
  let I : Fin (n + 1) → Fin (n + 1) → ℝ := fun j i ↦ if i = j then 1 else 0
  have hI : ∀ j, Measurable (I j) := fun j ↦ measurable_of_countable _
  have hIJ : ∀ j, Integrable (fun ω ↦ I j (J t ω)) μ := fun j ↦
    Integrable.of_bound ((hI j).comp (hJ.measurable t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by simp only [I]; split_ifs <;> simp)
  have hpt : ∀ ω, F (run (fun s ↦ J s ω) (t + 1)) =
      ∑ j, F (step (run (fun s ↦ J s ω) t) j) * I j (J t ω) := fun ω ↦ by
    simp [run, I]
  have hind : ∀ j, IndepFun (fun ω ↦ F (step (run (fun s ↦ J s ω) t) j))
      (fun ω ↦ I j (J t ω)) μ := fun j ↦ by
    have h := hJ.indep.indepFun_finset (range t) {t} (by simp) hJ.measurable
    rw [run_factor (fun x ↦ F (step x j)) t]
    exact h.comp (ψ := fun y : ({t} : Finset ℕ) → Fin (n + 1) ↦ I j (y ⟨t, mem_singleton_self t⟩))
      (measurable_of_countable _) (measurable_of_countable _)
  have hprob : ∀ j, ∫ ω, I j (J t ω) ∂μ = 1 / ((n : ℝ) + 1) := fun j ↦ by
    have hs : MeasurableSet {ω | J t ω = j} := hJ.measurable t (measurableSet_singleton j)
    rw [← hJ.uniform t j, ← integral_indicator_one hs]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [I, Set.indicator_apply]
  have hterm : ∀ j, ∫ ω, F (step (run (fun s ↦ J s ω) t) j) * I j (J t ω) ∂μ =
      ev J μ t (fun x ↦ F (step x j)) * (1 / ((n : ℝ) + 1)) := fun j ↦ by
    rw [← hprob j]
    exact (hind j).integral_fun_mul_eq_mul_integral
      (measurable_run hJ (fun x ↦ F (step x j)) t).aestronglyMeasurable
      (hIJ j).aestronglyMeasurable
  have hint : ∀ j ∈ univ, Integrable
      (fun ω ↦ F (step (run (fun s ↦ J s ω) t) j) * I j (J t ω)) μ := fun j _ ↦
    (hind j).integrable_mul (integrable_run hJ (fun x ↦ F (step x j)) t) (hIJ j)
  have hdiv : (fun x ↦ (∑ j, F (step x j)) / ((n : ℝ) + 1)) =
      fun x ↦ (1 / ((n : ℝ) + 1)) * ∑ j, F (step x j) := by funext x; ring
  rw [hdiv, ev_mul, ev_sum hJ, mul_sum]
  unfold ev at hterm ⊢
  rw [integral_congr_ae (ae_of_all _ hpt), integral_finsetSum _ hint]
  exact sum_congr rfl fun j _ ↦ by rw [hterm j, mul_comm]

end Average

/-! ### Following the marked card -/

/-- The position of the card that started at the bottom. -/
def pos (σ : Deck n) : ℕ := σ.symm (Fin.last n)

lemma pos_le (σ : Deck n) : pos σ ≤ n := Nat.lt_succ_iff.mp (σ.symm (Fin.last n)).isLt

lemma pos_eq_iff {σ : Deck n} {i : Fin (n + 1)} : pos σ = i ↔ σ i = Fin.last n := by
  unfold pos
  rw [← Fin.ext_iff, Equiv.symm_apply_eq, eq_comm]

lemma top_eq_last_iff {σ : Deck n} : σ 0 = Fin.last n ↔ pos σ = 0 := by
  rw [← pos_eq_iff]; rfl

/-- The marked card moves up by one if the top card lands at its position or lower. -/
lemma pos_shuffle {σ : Deck n} (hσ : pos σ ≠ 0) (j : Fin (n + 1)) :
    pos (shuffle j σ) = if pos σ ≤ j then pos σ - 1 else pos σ := by
  have hle := pos_le σ
  have hσp : σ ⟨pos σ, by omega⟩ = Fin.last n := pos_eq_iff.mp rfl
  split_ifs with h
  · have hlt : (⟨pos σ - 1, by omega⟩ : Fin (n + 1)) < j := by
      rw [Fin.lt_def]; simp only; omega
    refine (pos_eq_iff (i := ⟨pos σ - 1, by omega⟩)).mpr ?_
    rw [shuffle_of_lt hlt, ← hσp]
    congr 1
    refine Fin.ext ?_
    rw [Fin.val_add_one_of_lt (lt_of_lt_of_le hlt (Fin.le_last j))]
    simp only
    omega
  · refine (pos_eq_iff (i := ⟨pos σ, by omega⟩)).mpr ?_
    rw [shuffle_of_gt (by rw [Fin.lt_def]; simp only; omega), hσp]

/-- A function of the marked card's position, set to `0` once that card has been reinserted. -/
noncomputable def track (f : ℕ → ℝ) (x : State n) : ℝ := if x.2 then 0 else f (pos x.1)

lemma sum_step_track (f : ℕ → ℝ) (x : State n) :
    (∑ j, track f (step x j)) / ((n : ℝ) + 1) = track (fun p ↦ if p = 0 then 0 else
      (((n : ℝ) + 1 - p) * f (p - 1) + p * f p) / (n + 1)) x := by
  obtain ⟨σ, b⟩ := x
  cases b with
  | true => simp [track, step]
  | false =>
    by_cases h0 : pos σ = 0
    · simp [track, step, h0, top_eq_last_iff.mpr h0]
    · have hf : decide (σ 0 = Fin.last n) = false :=
        decide_eq_false fun h ↦ h0 (top_eq_last_iff.mp h)
      have hle := pos_le σ
      have hs : ∀ j : Fin (n + 1), track f (step (σ, false) j) =
          if pos σ - 1 < (j : ℕ) then f (pos σ - 1) else f (pos σ) := fun j ↦ by
        simp only [track, step, hf, Bool.or_false, Bool.false_eq_true, ite_false, pos_shuffle h0]
        by_cases h : pos σ ≤ j
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [sum_congr rfl fun j _ ↦ hs j,
        Secretary.sum_fin_push (show pos σ - 1 < n by omega)]
      simp only [track, Bool.false_eq_true, ite_false, h0]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring

lemma pos_one : pos (1 : Deck n) = n := rfl

/-! ### The expected value of `T` -/

/-- The expected number of shuffles still to come when the marked card is at position `p`:
`N/(N - p) + ⋯ + N/N`. -/
noncomputable def remaining (n p : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ∑ i ∈ range (p + 1), 1 / ((n : ℝ) + 1 - i)

lemma remaining_nonneg {p : ℕ} (hp : p ≤ n) : 0 ≤ remaining n p := by
  refine mul_nonneg (by positivity) (sum_nonneg fun i hi ↦ ?_)
  have : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by have := mem_range.mp hi; omega)
  exact div_nonneg zero_le_one (by linarith)

lemma remaining_mono {p : ℕ} (hp : p ≤ n) : remaining n p ≤ remaining n n := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_subset_range.mpr (by omega)) fun i hi _ ↦ ?_) (by positivity)
  have : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by have := mem_range.mp hi; omega)
  exact div_nonneg zero_le_one (by linarith)

/-- Starting from the bottom, it is `N · H_N`. -/
lemma remaining_self (n : ℕ) : remaining n n = ((n : ℝ) + 1) * (harmonic (n + 1) : ℚ) := by
  unfold remaining harmonic
  rw [← sum_range_reflect]
  push_cast
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have : i ≤ n := by have := mem_range.mp hi; omega
  rw [Nat.cast_sub this, one_div]
  congr 1
  ring

/-- Each shuffle lowers `remaining` by exactly `1` on average. -/
lemma remaining_step {p : ℕ} (hp : p ≤ n) :
    (if p = 0 then 0 else (((n : ℝ) + 1 - p) * remaining n (p - 1) + p * remaining n p) /
      (n + 1)) = remaining n p - 1 := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  split_ifs with h
  · subst h
    simp only [remaining, zero_add, range_one, sum_singleton, Nat.cast_zero, sub_zero]
    field_simp
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq : (n : ℝ) + 1 - ((q + 1 : ℕ) : ℝ) ≠ 0 := by
      have : ((q + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hp
      linarith
    have hr : remaining n (q + 1) =
        remaining n q + (n + 1) * (1 / ((n : ℝ) + 1 - ((q + 1 : ℕ) : ℝ))) := by
      unfold remaining; rw [sum_range_succ _ (q + 1), mul_add]
    rw [Nat.add_sub_cancel, hr]
    field_simp
    ring

/-- `1` while the marked card has not been reinserted, then `0`. -/
noncomputable def undone (x : State n) : ℝ := track (fun _ ↦ 1) x

lemma undone_nonneg (x : State n) : 0 ≤ undone x := by
  unfold undone track; split_ifs <;> norm_num

section Expectation

variable (hJ : UniformMoves J μ) [IsProbabilityMeasure μ]
include hJ

omit [IsProbabilityMeasure μ] in
lemma measurableSet_run (s : Set (State n)) (t : ℕ) :
    MeasurableSet {ω | run (fun i ↦ J i ω) t ∈ s} := by
  classical
  have h := measurable_run hJ (fun x ↦ if x ∈ s then 1 else 0) t (measurableSet_singleton 1)
  convert h using 1
  ext ω
  simp

omit [IsProbabilityMeasure μ] in
/-- `P(T > t)` as an average over the state. -/
lemma prob_T_gt (t : ℕ) : μ.real {ω | (t : ℕ∞) < T fun s ↦ J s ω} = ev J μ t undone := by
  have hs : MeasurableSet {ω | (t : ℕ∞) < T fun s ↦ J s ω} := by
    simp only [← run_snd_false]
    exact measurableSet_run hJ {x | x.2 = false} t
  rw [← integral_indicator_one hs]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ← run_snd_false, undone, track, Pi.one_apply]
  cases (run (fun s ↦ J s ω) t).2 <;> simp

lemma ev_remaining_succ (t : ℕ) : ev J μ (t + 1) (track (remaining n)) =
    ev J μ t (track (remaining n)) - ev J μ t undone := by
  rw [ev_succ hJ, ← ev_sub hJ]
  congr 1
  funext x
  rw [sum_step_track]
  unfold undone track
  split_ifs with h
  · simp
  · exact remaining_step (pos_le _)

lemma sum_ev_undone (m : ℕ) : ∑ t ∈ range m, ev J μ t undone =
    remaining n n - ev J μ m (track (remaining n)) := by
  induction m with
  | zero => rw [ev_zero]; simp [track, pos_one]
  | succ m ih => rw [sum_range_succ, ih, ev_remaining_succ hJ]; ring

lemma hasSum_ev_undone : HasSum (fun t ↦ ev J μ t undone) (remaining n n) := by
  have h0 : ∀ t, 0 ≤ ev J μ t undone := fun t ↦ integral_nonneg fun _ ↦ undone_nonneg _
  have hV0 : ∀ t, 0 ≤ ev J μ t (track (remaining n)) := fun t ↦ integral_nonneg fun ω ↦ by
    unfold track
    split_ifs
    · exact le_rfl
    · exact remaining_nonneg (pos_le _)
  have hsum : Summable fun t ↦ ev J μ t undone :=
    summable_of_sum_range_le h0 fun m ↦ by rw [sum_ev_undone hJ]; linarith [hV0 m]
  -- `remaining` is bounded, so its average is at most a constant times `P(T > t) → 0`.
  have hV : ∀ t, ev J μ t (track (remaining n)) ≤ remaining n n * ev J μ t undone := fun t ↦ by
    rw [← ev_mul]
    refine ev_mono hJ (fun x ↦ ?_) t
    unfold undone track
    split_ifs
    · simp
    · simpa using remaining_mono (pos_le _)
  have hlim : Filter.Tendsto (fun t ↦ ev J μ t (track (remaining n))) Filter.atTop (nhds 0) :=
    squeeze_zero hV0 hV (by simpa using hsum.tendsto_atTop_zero.const_mul (remaining n n))
  rw [hasSum_iff_tendsto_nat_of_nonneg h0]
  simp only [sum_ev_undone hJ]
  simpa using hlim.const_sub (remaining n n)

omit hJ [IsProbabilityMeasure μ] in
/-- A number is the count of the `t` below it. -/
lemma tsum_ite_lt (x : ℕ∞) :
    ∑' t : ℕ, (if (t : ℕ∞) < x then (1 : ℝ≥0∞) else 0) = (x : ℝ≥0∞) := by
  induction x using ENat.recTopCoe with
  | top => simp
  | coe m =>
    rw [tsum_eq_sum (s := range m) fun t ht ↦ ite_eq_right (by simpa using ht),
      sum_congr rfl fun t ht ↦ ite_eq_left (by simpa using ht)]
    simp

/-- **The expected number of shuffles is `N · H_N`**, for a deck of `N = n + 1` cards. -/
theorem lintegral_T : ∫⁻ ω, (T fun s ↦ J s ω : ℝ≥0∞) ∂μ =
    ENNReal.ofReal (((n : ℝ) + 1) * (harmonic (n + 1) : ℚ)) := by
  have hs : ∀ t : ℕ, MeasurableSet {ω | (t : ℕ∞) < T fun s ↦ J s ω} := fun t ↦ by
    simp only [← run_snd_false]
    exact measurableSet_run hJ {x | x.2 = false} t
  simp only [← tsum_ite_lt]
  rw [lintegral_tsum fun t ↦ (Measurable.ite (hs t) measurable_const
    measurable_const).aemeasurable]
  have hterm : ∀ t : ℕ, ∫⁻ ω, (if (t : ℕ∞) < T fun s ↦ J s ω then (1 : ℝ≥0∞) else 0) ∂μ =
      ENNReal.ofReal (ev J μ t undone) := fun t ↦ by
    have := lintegral_indicator_one (μ := μ) (hs t)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] at this
    rw [this, ← prob_T_gt hJ, ofReal_measureReal]
  simp only [hterm]
  have h0 : ∀ t, 0 ≤ ev J μ t undone := fun t ↦ integral_nonneg fun _ ↦ undone_nonneg _
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 (hasSum_ev_undone hJ).summable,
    (hasSum_ev_undone hJ).tsum_eq, remaining_self]

/-! ### The tail of `T` -/

omit hJ [IsProbabilityMeasure μ] in
/-- A weight that shrinks by the factor `1 - 1/(2N)` per shuffle: `1/√k`, where `k = n - p` is
the number of cards below the marked one, and `2` for `k = 0`. -/
noncomputable def tailWeight (n p : ℕ) : ℝ := if n - p = 0 then 2 else 1 / Real.sqrt (n - p : ℕ)

omit hJ [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma tailWeight_pos (n p : ℕ) : 0 < tailWeight n p := by
  unfold tailWeight
  split_ifs with h
  · norm_num
  · have : (0 : ℝ) < (n - p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
    positivity

omit hJ [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma one_le_sqrt_mul_tailWeight (n p : ℕ) :
    1 ≤ Real.sqrt ((n : ℝ) + 1) * tailWeight n p := by
  unfold tailWeight
  split_ifs with h
  · have : 1 ≤ Real.sqrt ((n : ℝ) + 1) := Real.one_le_sqrt.mpr (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    linarith
  · have hk : (0 : ℝ) < (n - p : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hk), one_mul]
    refine Real.sqrt_le_sqrt ?_
    have : ((n - p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n p
    linarith

omit hJ [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
lemma tailWeight_step {p : ℕ} (hp : p ≤ n) :
    (if p = 0 then 0 else (((n : ℝ) + 1 - p) * tailWeight n (p - 1) + p * tailWeight n p) /
      (n + 1)) ≤ (1 - 1 / (2 * ((n : ℝ) + 1))) * tailWeight n p := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  split_ifs with h
  · refine mul_nonneg ?_ (tailWeight_pos _ _).le
    rw [sub_nonneg, div_le_one (by linarith)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = p + k := ⟨n - p, by omega⟩
    have hnp : n - p = k := by omega
    have hnp1 : n - (p - 1) = k + 1 := by omega
    have hkey : ((k : ℝ) + 1) * tailWeight n (p - 1) ≤ ((k : ℝ) + 1 / 2) * tailWeight n p := by
      unfold tailWeight
      rw [hnp, hnp1, ite_eq_right (Nat.succ_ne_zero k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [ite_eq_right (by omega)]
        have h1 := Secretary.sqrt_step k
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
        have hs : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
        have hs1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
        push_cast
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ hs1 hs]
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ k + 1)
        have e : ((k : ℝ) + 1) * (Real.sqrt (k + 1) * (1 - 1 / (2 * ((k : ℝ) + 1)))) =
            ((k : ℝ) + 1 / 2) * Real.sqrt (k + 1) := by field_simp; ring
        linarith
    have hn : (n : ℝ) = p + k := by exact_mod_cast hk
    have e2 : (1 - 1 / (2 * ((n : ℝ) + 1))) * tailWeight n p =
        ((n + 1 / 2) * tailWeight n p) / (n + 1) := by field_simp; ring
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [show (n : ℝ) + 1 - p = k + 1 by rw [hn]; ring,
      show ((n : ℝ) + 1 / 2) * tailWeight n p =
        ((k : ℝ) + 1 / 2) * tailWeight n p + p * tailWeight n p by rw [hn]; ring]
    linarith

lemma ev_tailWeight_le (t : ℕ) : ev J μ t (track (tailWeight n)) ≤
    2 * (1 - 1 / (2 * ((n : ℝ) + 1))) ^ t := by
  have h0 : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  induction t with
  | zero => rw [ev_zero]; simp [track, pos_one, tailWeight]
  | succ t ih =>
    calc ev J μ (t + 1) (track (tailWeight n))
        ≤ ev J μ t fun x ↦ (1 - 1 / (2 * ((n : ℝ) + 1))) * track (tailWeight n) x := by
          rw [ev_succ hJ]
          refine ev_mono hJ (fun x ↦ ?_) t
          rw [sum_step_track]
          unfold track
          split_ifs with h
          · simp
          · exact tailWeight_step (pos_le _)
      _ ≤ _ := by
          rw [ev_mul, pow_succ]
          linarith [mul_le_mul_of_nonneg_left ih h0]

/-- **The tail of `T`.** `P(T > t) ≤ 2 √N e^{-t/(2N)}`. -/
theorem prob_T_gt_le (t : ℕ) : μ.real {ω | (t : ℕ∞) < T fun s ↦ J s ω} ≤
    2 * Real.sqrt ((n : ℝ) + 1) * Real.exp (-(t / (2 * ((n : ℝ) + 1)))) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have h0 : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  rw [prob_T_gt hJ]
  calc ev J μ t undone
      ≤ ev J μ t fun x ↦ Real.sqrt ((n : ℝ) + 1) * track (tailWeight n) x := by
        refine ev_mono hJ (fun x ↦ ?_) t
        unfold undone track
        split_ifs
        · simp
        · exact one_le_sqrt_mul_tailWeight n _
    _ ≤ Real.sqrt ((n : ℝ) + 1) * (2 * (1 - 1 / (2 * ((n : ℝ) + 1))) ^ t) := by
        rw [ev_mul]
        exact mul_le_mul_of_nonneg_left (ev_tailWeight_le hJ t) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((n : ℝ) + 1) * (2 * Real.exp (-(1 / (2 * ((n : ℝ) + 1)))) ^ t) := by
        have h1 := Real.add_one_le_exp (-(1 / (2 * ((n : ℝ) + 1))))
        have h2 := pow_le_pow_left₀ h0 (by linarith : 1 - 1 / (2 * ((n : ℝ) + 1)) ≤
          Real.exp (-(1 / (2 * ((n : ℝ) + 1))))) t
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        ring_nf

end Expectation

/-! ### The deck is uniform once `T` has happened -/

open Classical in
/-- The indicator of the state `(σ, b)`. -/
noncomputable def at_ (σ : Deck n) (b : Bool) (x : State n) : ℝ := if x = (σ, b) then 1 else 0

/-- The deck before a shuffle with insert position `j` that produced `σ`. -/
def unshuffle (j : Fin (n + 1)) (σ : Deck n) : Deck n := σ * (j.cycleRange)⁻¹

lemma shuffle_eq_iff {j : Fin (n + 1)} {σ ρ : Deck n} :
    shuffle j ρ = σ ↔ ρ = unshuffle j σ := by
  unfold shuffle unshuffle
  rw [eq_mul_inv_iff_mul_eq]

/-- The card inserted at `j` was on top. -/
lemma unshuffle_zero (j : Fin (n + 1)) (σ : Deck n) : unshuffle j σ 0 = σ j := by
  have h := shuffle_self j (unshuffle j σ)
  rw [shuffle_eq_iff.mpr rfl] at h
  exact h.symm

lemma step_eq_iff {x : State n} {j : Fin (n + 1)} {σ : Deck n} {b : Bool} :
    step x j = (σ, b) ↔ x.1 = unshuffle j σ ∧ (x.2 || decide (σ j = Fin.last n)) = b := by
  unfold step
  rw [Prod.mk.injEq, shuffle_eq_iff]
  refine and_congr_right fun h ↦ ?_
  rw [h, unshuffle_zero]

section Uniform

variable (hJ : UniformMoves J μ) [IsProbabilityMeasure μ]
include hJ

/-- The marked card has not been reinserted after the shuffle exactly when it had not been
before and it was not the card on top. -/
lemma ev_undone_succ (σ : Deck n) (t : ℕ) : ev J μ (t + 1) (at_ σ false) =
    (∑ j, if σ j = Fin.last n then 0 else ev J μ t (at_ (unshuffle j σ) false)) / (n + 1) := by
  classical
  rw [ev_succ hJ]
  have : (fun x : State n ↦ (∑ j, at_ σ false (step x j)) / ((n : ℝ) + 1)) = fun x ↦
      (1 / ((n : ℝ) + 1)) * ∑ j, (if σ j = Fin.last n then 0 else 1) *
        at_ (unshuffle j σ) false x := by
    funext x
    rw [div_eq_mul_one_div, mul_comm]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    unfold at_
    obtain ⟨ρ, b⟩ := x
    simp only [step_eq_iff, Prod.mk.injEq, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    split_ifs <;> simp_all
  rw [this, ev_mul, ev_sum hJ, one_div, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ev_mul]
  split_ifs <;> simp

/-- After a shuffle the marked card has been reinserted if it had been before, or if it was on
top. -/
lemma ev_done_succ (σ : Deck n) (t : ℕ) : ev J μ (t + 1) (at_ σ true) =
    (∑ j, (ev J μ t (at_ (unshuffle j σ) true) +
      if σ j = Fin.last n then ev J μ t (at_ (unshuffle j σ) false) else 0)) / (n + 1) := by
  classical
  rw [ev_succ hJ]
  have : (fun x : State n ↦ (∑ j, at_ σ true (step x j)) / ((n : ℝ) + 1)) = fun x ↦
      (1 / ((n : ℝ) + 1)) * ∑ j, (at_ (unshuffle j σ) true x +
        (if σ j = Fin.last n then 1 else 0) * at_ (unshuffle j σ) false x) := by
    funext x
    rw [div_eq_mul_one_div, mul_comm]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    unfold at_
    obtain ⟨ρ, b⟩ := x
    simp only [step_eq_iff, Prod.mk.injEq, Bool.or_eq_true, decide_eq_true_iff]
    cases b <;> split_ifs <;> simp_all
  rw [this, ev_mul, ev_sum hJ, one_div, inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ev_add hJ, ev_mul]
  split_ifs <;> simp

/-- **The cards below the marked one are in uniformly random order**: rearranging them (`τ`
fixes the marked card's position and everything above it) does not change the probability. -/
theorem undone_invariant (t : ℕ) : ∀ (σ τ : Deck n), (∀ i : Fin (n + 1), i ≤ pos σ → τ i = i) →
    ev J μ t (at_ (σ * τ) false) = ev J μ t (at_ σ false) := by
  induction t with
  | zero =>
    intro σ τ hτ
    rw [ev_zero, ev_zero]
    -- At the start the marked card is at the bottom, so there is nothing to rearrange.
    have key : ∀ ρ : Deck n, (∀ i : Fin (n + 1), (i : ℕ) ≤ n → ρ i = i) → ρ = 1 :=
      fun ρ h ↦ Equiv.ext fun i ↦ h i (Nat.lt_succ_iff.mp i.isLt)
    have h : (1 : Deck n) = σ * τ ↔ 1 = σ := by
      constructor
      · intro h
        have hp : σ.symm (Fin.last n) = Fin.last n := by
          have h1 : (σ * τ) (σ.symm (Fin.last n)) = Fin.last n := by
            rw [Perm.mul_apply, hτ _ le_rfl, Equiv.apply_symm_apply]
          rwa [← h, Perm.one_apply] at h1
        have : τ = 1 := key τ fun i hi ↦ hτ i (by unfold pos; rw [hp]; exact hi)
        rwa [this, mul_one] at h
      · rintro rfl
        rw [key τ fun i hi ↦ hτ i hi, mul_one]
    unfold at_
    simp only [Prod.mk.injEq, and_true, h]
  | succ t ih =>
    intro σ τ hτ
    rw [ev_undone_succ hJ, ev_undone_succ hJ]
    congr 1
    set p : Fin (n + 1) := σ.symm (Fin.last n) with hp
    have hσp : σ p = Fin.last n := by rw [hp, Equiv.apply_symm_apply]
    have hposp : pos σ = p := rfl
    -- `τ` maps the positions below `p` to themselves.
    have hτlt : ∀ j, p < j → p < τ j := fun j hj ↦ by
      by_contra h
      have h1 := hτ (τ j) (by rw [hposp]; exact Fin.le_def.mp (not_lt.mp h))
      have := τ.injective h1
      rw [this] at h
      exact h hj
    -- Match insert position `j` for `σ τ` with insert position `τ j` for `σ`.
    refine Fintype.sum_equiv τ _ _ fun j ↦ ?_
    rw [Perm.mul_apply]
    split_ifs with hj
    · rfl
    have hjp : j ≠ p := fun h ↦ hj (by rw [h, hτ p le_rfl, hσp])
    have hd : unshuffle j (σ * τ) = unshuffle (τ j) σ *
        ((τ j).cycleRange * τ * (j.cycleRange)⁻¹) := by
      unfold unshuffle; group
    rw [hd]
    refine ih _ _ fun i hi ↦ ?_
    -- Position `i` of the old deck, in terms of the position `m` it moved to.
    obtain ⟨m, rfl⟩ := (j.cycleRange).surjective i
    simp only [Perm.mul_apply, inv_apply_self]
    rcases lt_or_gt_of_ne hjp with hlt | hgt
    · -- The top card was inserted above the marked card.
      have hτj : τ j = j := hτ j (Fin.le_def.mp hlt.le)
      rw [hτj] at hi ⊢
      have hpos : pos (unshuffle j σ) = p := by
        refine pos_eq_iff.mpr ?_
        have h := shuffle_of_gt hlt (unshuffle j σ)
        rw [shuffle_eq_iff.mpr rfl, hσp] at h
        exact h.symm
      rw [hpos] at hi
      have hm : m ≤ p := by
        by_contra h
        have h' := not_le.mp h
        rw [Fin.cycleRange_of_gt (hlt.trans h')] at hi
        exact h (Fin.le_def.mpr hi)
      rw [hτ m (Fin.le_def.mp hm)]
    · -- The top card was inserted below the marked card, which was one position lower before.
      have hτj := hτlt j hgt
      have hpn : p < Fin.last n := hgt.trans_le (Fin.le_last j)
      have hpos : pos (unshuffle (τ j) σ) = (p : ℕ) + 1 := by
        have h := shuffle_of_lt hτj (unshuffle (τ j) σ)
        rw [shuffle_eq_iff.mpr rfl, hσp] at h
        rw [← Fin.val_add_one_of_lt hpn]
        exact pos_eq_iff.mpr h.symm
      rw [hpos] at hi
      rcases lt_trichotomy m j with hm | rfl | hm
      · have hmv : ((j.cycleRange m : Fin (n + 1)) : ℕ) = m + 1 := by
          rw [Fin.cycleRange_of_lt hm, Fin.val_add_one_of_lt (hm.trans_le (Fin.le_last j))]
        have hmp : m ≤ p := Fin.le_def.mpr (by omega)
        rw [hτ m (Fin.le_def.mp hmp), Fin.cycleRange_of_lt hm,
          Fin.cycleRange_of_lt (hmp.trans_lt hτj)]
      · simp
      · exfalso
        rw [Fin.cycleRange_of_gt hm] at hi
        have h1 := Fin.lt_def.mp hm
        have h2 := Fin.lt_def.mp hgt
        omega

/-- With the marked card on top, all orders of the other cards are equally likely. -/
lemma undone_top {σ ρ : Deck n} (hσ : σ 0 = Fin.last n) (hρ : ρ 0 = Fin.last n) (t : ℕ) :
    ev J μ t (at_ σ false) = ev J μ t (at_ ρ false) := by
  have h := undone_invariant hJ t ρ (ρ⁻¹ * σ) fun i hi ↦ by
    rw [top_eq_last_iff.mp hρ] at hi
    have : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [this, Perm.mul_apply, hσ, ← hρ, inv_apply_self]
  rwa [mul_inv_cancel_left] at h

/-- All orders are equally likely once the marked card has been reinserted. -/
theorem done_const (t : ℕ) : ∀ σ ρ : Deck n,
    ev J μ t (at_ σ true) = ev J μ t (at_ ρ true) := by
  induction t with
  | zero => intro σ ρ; rw [ev_zero, ev_zero]; simp [at_]
  | succ t ih =>
    intro σ ρ
    rw [ev_done_succ hJ, ev_done_succ hJ, sum_add_distrib, sum_add_distrib]
    have h1 : ∀ σ : Deck n, (∑ j, if σ j = Fin.last n
        then ev J μ t (at_ (unshuffle j σ) false) else 0) =
        ev J μ t (at_ (unshuffle (σ.symm (Fin.last n)) σ) false) := fun σ ↦ by
      rw [sum_eq_single (σ.symm (Fin.last n))]
      · simp
      · intro j _ hj
        exact ite_eq_right fun h ↦ hj (by rw [← h, Equiv.symm_apply_apply])
      · simp
    rw [h1, h1, sum_congr rfl fun j _ ↦ ih (unshuffle j σ) 1,
      sum_congr rfl fun j _ ↦ ih (unshuffle j ρ) 1]
    congr 2
    exact undone_top hJ (by rw [unshuffle_zero, Equiv.apply_symm_apply])
      (by rw [unshuffle_zero, Equiv.apply_symm_apply]) t

omit [IsProbabilityMeasure μ] in
open Classical in
lemma prob_run (s : Set (State n)) (t : ℕ) :
    μ.real {ω | run (fun i ↦ J i ω) t ∈ s} = ev J μ t fun x ↦ if x ∈ s then 1 else 0 := by
  rw [← integral_indicator_one (measurableSet_run hJ s t)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [Set.indicator_apply]

/-- **The deck is exactly uniform once the bottom card has been reinserted.** For every order
`σ` and every `t`, `P(deck = σ, T ≤ t) = P(T ≤ t)/N!`. -/
theorem deck_uniform_of_T_le (σ : Deck n) (t : ℕ) :
    μ.real {ω | deck (fun s ↦ J s ω) t = σ ∧ T (fun s ↦ J s ω) ≤ t} =
      μ.real {ω | T (fun s ↦ J s ω) ≤ t} / ((n + 1)! : ℝ) := by
  classical
  have h1 : μ.real {ω | deck (fun s ↦ J s ω) t = σ ∧ T (fun s ↦ J s ω) ≤ t} =
      ev J μ t (at_ σ true) := by
    have := prob_run hJ {x | x = (σ, true)} t
    simp only [Set.mem_ofPred_eq, Prod.ext_iff, run_fst, run_snd] at this
    rw [this]
    simp only [ev, at_, Prod.ext_iff]
  have h2 : μ.real {ω | T (fun s ↦ J s ω) ≤ t} = ∑ ρ : Deck n, ev J μ t (at_ ρ true) := by
    have := prob_run hJ {x | x.2 = true} t
    simp only [Set.mem_ofPred_eq, run_snd] at this
    rw [this, ← ev_sum hJ]
    congr 1
    funext ⟨ρ, b⟩
    cases b <;> simp [at_]
  rw [h1, h2, sum_congr rfl fun ρ _ ↦ done_const hJ t ρ σ, sum_const, card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

/-- **Distance to uniform.** After `t` shuffles the probability of any set `A` of orders differs
from its uniform value `|A|/N!` by at most `P(T > t)`. -/
theorem abs_prob_deck_sub_le (A : Finset (Deck n)) (t : ℕ) :
    |μ.real {ω | deck (fun s ↦ J s ω) t ∈ A} - #A / ((n + 1)! : ℝ)| ≤
      μ.real {ω | (t : ℕ∞) < T fun s ↦ J s ω} := by
  classical
  have hT := prob_T_gt hJ t
  set q := μ.real {ω | (t : ℕ∞) < T fun s ↦ J s ω}
  set c := ev J μ t (at_ (1 : Deck n) true) with hc
  -- Split by whether the marked card has been reinserted.
  have hA : μ.real {ω | deck (fun s ↦ J s ω) t ∈ A} =
      #A * c + ev J μ t fun x ↦ if x.1 ∈ A then undone x else 0 := by
    have h := prob_run hJ {x | x.1 ∈ A} t
    simp only [Set.mem_ofPred_eq, run_fst] at h
    have h2 : (#A : ℝ) * c = ev J μ t fun x ↦ ∑ ρ ∈ A, at_ ρ true x := by
      rw [ev_sum hJ, sum_congr rfl fun ρ _ ↦ done_const hJ t ρ 1, sum_const, nsmul_eq_mul]
    rw [h, h2, ← ev_add hJ]
    congr 1
    funext ⟨ρ, b⟩
    cases b <;> simp [at_, undone, track]
  have hone : ((n + 1)! : ℝ) * c + q = 1 := by
    have h2 : ((n + 1)! : ℝ) * c = ev J μ t fun x ↦ ∑ ρ : Deck n, at_ ρ true x := by
      rw [ev_sum hJ, sum_congr rfl fun ρ _ ↦ done_const hJ t ρ 1, sum_const, card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [h2, hT, ← ev_add hJ]
    have : (fun x : State n ↦ (∑ ρ : Deck n, at_ ρ true x) + undone x) = fun _ ↦ 1 := by
      funext ⟨ρ, b⟩
      cases b <;> simp [at_, undone, track]
    rw [this]
    simp [ev]
  have hr0 : 0 ≤ ev J μ t fun x ↦ if x.1 ∈ A then undone x else 0 :=
    integral_nonneg fun ω ↦ by
      simp only
      split_ifs
      · exact undone_nonneg _
      · exact le_rfl
  have hr1 : (ev J μ t fun x ↦ if x.1 ∈ A then undone x else 0) ≤ q := by
    rw [hT]
    refine ev_mono hJ (fun x ↦ ?_) t
    split_ifs
    · exact le_rfl
    · exact undone_nonneg _
  have hf : (0 : ℝ) < (n + 1)! := by exact_mod_cast Nat.factorial_pos _
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hAle : (#A : ℝ) / (n + 1)! ≤ 1 := by
    rw [div_le_one hf]
    have := card_le_univ A
    rw [Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this
  have hA0 : (0 : ℝ) ≤ (#A : ℝ) / (n + 1)! := by positivity
  have hcq : (#A : ℝ) * c = (#A : ℝ) / (n + 1)! * (1 - q) := by
    rw [← hone]; field_simp; ring
  rw [hA, hcq, abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hAle hq0]
  · linarith [mul_nonneg hA0 hq0]

/-- **Mixing time.** After at least `N log N + c N` shuffles of `N = n + 1` cards, the
probability of any set of orders is within `2 e^{-c/2}` of its uniform value. -/
theorem mixing_time {c : ℝ} {t : ℕ}
    (ht : ((n : ℝ) + 1) * Real.log (n + 1) + c * (n + 1) ≤ t) (A : Finset (Deck n)) :
    |μ.real {ω | deck (fun s ↦ J s ω) t ∈ A} - #A / ((n + 1)! : ℝ)| ≤
      2 * Real.exp (-(c / 2)) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  refine ((abs_prob_deck_sub_le hJ A t).trans (prob_T_gt_le hJ t)).trans ?_
  have hs : Real.sqrt ((n : ℝ) + 1) = Real.exp (Real.log (n + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN]; ring_nf
  rw [hs, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
  have h : Real.log (n + 1) / 2 + c / 2 ≤ t / (2 * ((n : ℝ) + 1)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

end Uniform

/-! ### The model is not empty -/

/-- Independent uniform insert positions exist. -/
theorem exists_uniformMoves (n : ℕ) : ∃ (μ : Measure (ℕ → Fin (n + 1)))
    (_ : IsProbabilityMeasure μ), UniformMoves (fun t ω ↦ ω t) μ := by
  let ν : Measure (Fin (n + 1)) := uniformOn Set.univ
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  refine ⟨Measure.infinitePi fun _ ↦ ν, inferInstance, fun t ↦ measurable_pi_apply t, ?_,
    fun t j ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  · have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) t).measureReal_preimage
      (measurableSet_singleton j).nullMeasurableSet
    change (Measure.infinitePi fun _ : ℕ ↦ ν).real ((fun ω ↦ ω t) ⁻¹' {j}) = _
    rw [h]
    rw [measureReal_def]
    simp only [ν, uniformOn_univ, Measure.count_singleton, Fintype.card_fin, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
    push_cast
    rfl

end CardShuffling
