/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.OddsBound
import SecretaryProblem.Stopping

/-!
# The secretary problem as a corollary of the odds theorem

Bruss's odds theorem (`Odds.lean`) gives the secretary problem back. Let event `k` be
"the item at position `k` (time `k + 1`) is a candidate", that is, better than every item
before it. Then:

* `prob_pattern`: under a uniformly random ranking these events are **independent**, and
  event `k` has probability `1/(k + 1)` (Rényi's theorem on relative ranks). So the
  candidate pattern of a random ranking follows the odds model with `p k = 1/(k + 1)`.
* `wins_pattern_iff`: a rule that stops at a candidate wins in the odds model, stopping at
  the last success, exactly when it stops at the best item.
* `W_cand`: in this model the odds threshold rule's win probability `W s` is the report's
  `winProb n s`, so the odds `r_k = 1/k` and `R s` is the harmonic tail `H n s`.
* `secretary_of_odds` and `secretary_odds_rule`: **the secretary problem as a corollary.**
  No rule that decides from the candidates seen so far picks the best item with probability
  above `winProb n t*`, and the odds threshold rule reaches it.
* `inv_e_le_secretary`: by Bruss's bound that probability is at least `1/e` for every `n`.

`Stopping.lean` proves the stronger statement for rules that can see the whole relative
order of the items seen so far. Here the rule sees only which items were candidates, which is
the information the odds theorem allows; the optimal rule needs nothing more.

The odds threshold and the report's `t*` can differ when a harmonic tail is exactly `1`
(for `n = 2`, `H 2 1 = 1`, the odds threshold is `1` and `t* = 0`); both thresholds then
win with the same probability.
-/

open Finset Equiv
open scoped Nat

namespace Secretary

/-- The probability that the item at position `k` is a candidate. -/
noncomputable def candProb (k : ℕ) : ℝ := 1 / (k + 1)

open Classical in
/-- The candidate pattern of a ranking: `pattern σ k = true` when position `k` is a
candidate. -/
noncomputable def pattern {n : ℕ} (σ : Perm (Fin n)) : Fin n → Bool :=
  fun i ↦ decide (IsCand σ i)

lemma candProb_nonneg (k : ℕ) : 0 ≤ candProb k := by
  unfold candProb; positivity

lemma candProb_le_one (k : ℕ) : candProb k ≤ 1 := by
  unfold candProb
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma candProb_lt_one {k : ℕ} (hk : 1 ≤ k) : candProb k < 1 := by
  unfold candProb
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

private lemma decide_eq_bool_iff {P : Prop} [Decidable P] {b : Bool} :
    decide P = b ↔ (P ↔ b = true) := by
  cases b <;> simp

/-! ### The candidate events are independent -/

lemma pattern_succ {m : ℕ} (σ : Perm (Fin (m + 1))) (ω : Fin (m + 1) → Bool) :
    pattern σ = ω ↔ pattern (res σ) = (fun i ↦ ω i.castSucc) ∧
      (((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0 ↔ ω (Fin.last m) = true) := by
  simp only [funext_iff]
  rw [Fin.forall_fin_succ']
  unfold pattern
  simp only [decide_eq_bool_iff, Fin.val_last, Fin.val_castSucc]
  refine and_congr (forall_congr' fun i ↦ ?_) ?_
  · rw [isCand_iff_res σ i.isLt]
  · rw [isCand_last_iff]

lemma weight_succ {m : ℕ} (ω : Fin (m + 1) → Bool) :
    Odds.weight candProb (m + 1) ω = Odds.weight candProb m (fun i ↦ ω i.castSucc) *
      (if ω (Fin.last m) then candProb m else 1 - candProb m) := by
  unfold Odds.weight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- **Rényi's theorem.** Under a uniformly random ranking, the events "position `k` is a
candidate" are independent with probabilities `1/(k + 1)`: every candidate pattern `ω` has
the probability the odds model gives it. -/
theorem prob_pattern : ∀ (n : ℕ) (ω : Fin n → Bool),
    prob n (fun σ ↦ pattern σ = ω) = Odds.weight candProb n ω := by
  intro n
  induction n with
  | zero =>
    intro ω
    have : N 0 (fun σ ↦ pattern σ = ω) = 0 ! := by
      rw [← N_true]
      exact N_congr fun σ ↦ iff_true_intro (funext fun i ↦ i.elim0)
    simp [prob, this, Odds.weight]
  | succ m ih =>
    intro ω
    have hN : N (m + 1) (fun σ ↦ pattern σ = ω) =
        Nat.card {v : Fin (m + 1) // ((v : ℕ) = 0 ↔ ω (Fin.last m) = true)} *
          N m (fun π ↦ pattern π = fun i ↦ ω i.castSucc) := by
      rw [← N_peel]
      exact N_congr fun σ ↦ (pattern_succ σ ω).trans and_comm
    have hc : (Nat.card {v : Fin (m + 1) // ((v : ℕ) = 0 ↔ ω (Fin.last m) = true)} : ℝ) =
        if ω (Fin.last m) then 1 else m := by
      by_cases h : ω (Fin.last m) = true
      · simp only [h, iff_true, ite_true]
        exact_mod_cast card_val_eq_zero m
      · simp only [h, iff_false, ite_false, Bool.false_eq_true]
        exact_mod_cast card_val_ne_zero m
    have h := ih (fun i ↦ ω i.castSucc)
    unfold prob at h ⊢
    rw [hN, Nat.cast_mul, hc, weight_succ, ← h, Nat.factorial_succ, Nat.cast_mul]
    unfold candProb
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    push_cast
    split_ifs
    · field_simp
    · field_simp
      ring

/-- Any event about the candidate pattern has the probability the odds model gives it. -/
theorem prob_comp_pattern {n : ℕ} (E : (Fin n → Bool) → Prop) :
    prob n (fun σ ↦ E (pattern σ)) = Odds.prob candProb n E := by
  classical
  have hcount := N_eq_sum (fun σ ↦ E (pattern σ)) (fun ω σ ↦ E ω ∧ pattern σ = ω)
    (fun σ ↦ ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h, hω⟩ ↦ hω ▸ h⟩)
    (fun _ _ _ h h' ↦ h.2.symm.trans h'.2)
  unfold prob
  rw [hcount, Nat.cast_sum, sum_div]
  unfold Odds.prob
  refine sum_congr rfl fun ω _ ↦ ?_
  split_ifs with hE
  · rw [← prob_pattern n ω]
    unfold prob
    rw [N_congr fun σ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hE, h⟩⟩]
  · rw [N_congr (F := fun _ ↦ False) fun σ ↦ iff_false_intro fun h ↦ hE h.1, N_false]
    simp

/-- Winning in the odds model, applied to the candidate pattern, is stopping at the best
item. -/
lemma wins_pattern_iff {n : ℕ} (rule : Odds.StopRule n) (σ : Perm (Fin n)) :
    Odds.Wins rule (pattern σ) ↔ ∃ i, Odds.StopsAt rule i (pattern σ) ∧ IsBest σ i := by
  unfold Odds.Wins
  refine exists_congr fun i ↦ and_congr_right fun hs ↦ ?_
  rw [isBest_iff]
  have hc : IsCand σ i := by simpa [pattern] using hs.1
  constructor
  · intro h
    refine ⟨hc, fun j hj hcj ↦ ?_⟩
    have := h ⟨j, hcj.lt⟩ hj
    simp [pattern, hcj] at this
  · rintro ⟨-, hno⟩ j hj
    simpa [pattern] using hno j hj

/-! ### The odds model with `p k = 1/(k + 1)` -/

lemma Q_cand {n : ℕ} : ∀ d s, 1 ≤ s → s + d = n → Odds.Q candProb n s = s / n := by
  intro d
  induction d with
  | zero =>
    intro s hs h
    obtain rfl : n = s := by omega
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [Odds.Q, Ico_self, prod_empty]
    rw [div_self this]
  | succ d ih =>
    intro s hs h
    rw [Odds.Q_succ (by omega), ih (s + 1) (by omega) (by omega), candProb]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast
    field_simp
    ring

lemma r_cand {j : ℕ} (hj : 1 ≤ j) : Odds.r candProb j = 1 / j := by
  unfold Odds.r candProb
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (1 : ℝ) - 1 / (j + 1) = j / (j + 1) := by field_simp; ring
  rw [h1]
  field_simp

lemma R_cand {n s : ℕ} (hs : 1 ≤ s) : Odds.R candProb n s = H n s :=
  sum_congr rfl fun j hj ↦ r_cand (by have := (mem_Ico.mp hj).1; omega)

/-- In this model the odds threshold rule with threshold `s` wins with the report's
probability `winProb n s`. -/
lemma W_cand {n s : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n) : Odds.W candProb n s = winProb n s := by
  rw [winProb_eq hsn]
  split_ifs with hs
  · subst hs
    rw [Odds.W_succ (by omega), Q_cand (n - 1) 1 le_rfl (by omega)]
    simp [candProb]
  · have hs1 : 1 ≤ s := by omega
    rw [Odds.W_eq_Q_mul_R (fun j hj ↦ candProb_lt_one (by have := (mem_Ico.mp hj).1; omega)),
      Q_cand (n - s) s hs1 (by omega), R_cand hs1]

/-! ### The secretary problem -/

/-- **The secretary problem from the odds theorem.** No rule that decides from the candidates
seen so far picks the best item with probability above `winProb n t*`. -/
theorem secretary_of_odds {n : ℕ} (hn : 1 ≤ n) (rule : Odds.StopRule n)
    (hrule : Odds.Adapted rule) :
    prob n (fun σ ↦ ∃ i, Odds.StopsAt rule i (pattern σ) ∧ IsBest σ i) ≤
      winProb n (tstar n) := by
  have h := Odds.prob_wins_le n candProb candProb_nonneg candProb_le_one
    (fun _ hk ↦ candProb_lt_one hk) rule hrule
  rw [← prob_comp_pattern] at h
  calc prob n (fun σ ↦ ∃ i, Odds.StopsAt rule i (pattern σ) ∧ IsBest σ i)
      = prob n (fun σ ↦ Odds.Wins rule (pattern σ)) := by
        unfold prob
        rw [N_congr fun σ ↦ (wins_pattern_iff rule σ).symm]
    _ ≤ Odds.W candProb n (Odds.oddsThreshold candProb n) := h
    _ = winProb n (Odds.oddsThreshold candProb n) := W_cand hn Odds.oddsThreshold_le
    _ ≤ winProb n (tstar n) := winProb_le_tstar n _

/-- The odds threshold rule reaches the optimum: it picks the best item with probability
`winProb n t*`, the value `v(1)` of Theorem 3.1. -/
theorem secretary_odds_rule {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun σ ↦ ∃ i, Odds.StopsAt (Odds.thresholdRule n (Odds.oddsThreshold candProb n))
      i (pattern σ) ∧ IsBest σ i) = winProb n (tstar n) := by
  refine le_antisymm (secretary_of_odds hn _ (Odds.thresholdRule_adapted n _)) ?_
  calc winProb n (tstar n) = Odds.W candProb n (tstar n) := (W_cand hn (tstar_lt hn).le).symm
    _ ≤ Odds.W candProb n (Odds.oddsThreshold candProb n) :=
        Odds.W_le_W_oddsThreshold candProb_nonneg candProb_le_one
          (fun _ hk ↦ candProb_lt_one hk) _
    _ = Odds.prob candProb n
          (Odds.Wins (Odds.thresholdRule n (Odds.oddsThreshold candProb n))) := by
        rw [Odds.prob_congr fun _ ↦ Odds.wins_thresholdRule_iff, Odds.prob_winThreshold]
    _ = _ := by
        rw [← prob_comp_pattern]
        unfold prob
        rw [N_congr fun σ ↦ wins_pattern_iff _ σ]

/-- The first candidate is certain, so the finite odds bound applies for every n ≥ 1. -/
theorem finite_bound_le_secretary {n : ℕ} (hn : 1 ≤ n) :
    ((1 + 1 / (n : ℝ)) ^ n)⁻¹ ≤ winProb n (tstar n) := by
  refine le_trans (Odds.finite_odds_bound_W hn candProb_nonneg candProb_le_one
    (fun _ hk ↦ candProb_lt_one hk) (.inl (by simp [candProb]))) ?_
  rw [W_cand hn Odds.oddsThreshold_le]
  exact winProb_le_tstar n _

/-- Bruss's `1/e` bound applies to the secretary problem, whose first event is certain: the
optimal rule wins with probability at least `1/e` for every `n ≥ 1`. (`Monotone.lean` proves
the same bound from the monotonicity in `n`.) -/
theorem inv_e_le_secretary {n : ℕ} (hn : 1 ≤ n) : Real.exp (-1) ≤ winProb n (tstar n) :=
  calc Real.exp (-1) ≤ Odds.W candProb n (Odds.oddsThreshold candProb n) :=
        Odds.exp_neg_one_le_W candProb_nonneg candProb_le_one (fun _ hk ↦ candProb_lt_one hk) hn
          (.inl (by simp [candProb]))
    _ = winProb n (Odds.oddsThreshold candProb n) := W_cand hn Odds.oddsThreshold_le
    _ ≤ winProb n (tstar n) := winProb_le_tstar n _

end Secretary
