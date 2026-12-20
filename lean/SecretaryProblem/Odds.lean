/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# Bruss's odds theorem

There are `n` independent events, observed one at a time in the order `0, 1, …, n - 1`.
Event `k` happens (a *success*) with probability `p k`. We may stop at most once, right after
a success, and we win if that success is the last one. Bruss's odds theorem (2000) says what
to do: add up the odds `r k = p k / (1 - p k)` from the end, find the last index `s*` where
this tail sum reaches `1`, and stop at the first success from `s*` on. The win probability is
`(∏_{k ≥ s*} (1 - p k)) · (∑_{k ≥ s*} r k)`.

The secretary problem is the case `p k = 1 / (k + 1)`: event `k` is "item `k + 1` is the best
so far", and these events are independent.

The file first studies threshold rules ("stop at the first success at index `s` or later"):

* `prob_winThreshold`: in the product model on `Fin n → Bool`, the threshold rule with
  threshold `s` wins with probability `W p n s = ∑_{k ≥ s} p k ∏_{j ≥ s, j ≠ k} (1 - p j)`,
  the probability of exactly one success from `s` on;
* `W_eq_Q_mul_R`: in odds form, `W p n s = Q p n s * R p n s`;
* `W_le_W_oddsThreshold`: no threshold beats the odds threshold `oddsThreshold p n`;
* `prob_winThreshold_le_oddsThreshold` combines the two.

It then proves the full theorem, over every stopping rule that cannot see the future
(`Adapted`):

* `prob_wins_le`: no such rule wins with probability more than `W p n (oddsThreshold p n)`;
* `odds_theorem`: the threshold rule with the odds threshold is optimal;
* `odds_theorem_value`: its win probability in odds form.

The proof is by induction on `n`. Conditioning on the first event (`prob_cons`), a rule either
stops there, and then wins exactly when no success follows, or goes on as a rule on the
remaining `n - 1` events. The inequality `step_bound` shows that neither choice can beat the
odds threshold.

We assume `0 ≤ p k ≤ 1` for every `k`, and `p k < 1` for `k ≥ 1`. Event `0` may be
certain, as in the secretary problem, where the first item is always the best so far.
-/

open Finset

namespace Secretary.Odds

variable (p : ℕ → ℝ) (n : ℕ)

/-- The odds `r k = p k / (1 - p k)` of event `k`. -/
noncomputable def r (k : ℕ) : ℝ := p k / (1 - p k)

/-- `Q p n s = ∏_{s ≤ j < n} (1 - p j)`: the probability of no success from `s` on. -/
noncomputable def Q (s : ℕ) : ℝ := ∏ j ∈ Ico s n, (1 - p j)

/-- `R p n s = ∑_{s ≤ j < n} r j`: the sum of the odds from `s` on. -/
noncomputable def R (s : ℕ) : ℝ := ∑ j ∈ Ico s n, r p j

/-- `W p n s`: the probability of exactly one success from `s` on, which is the win probability
of the threshold rule with threshold `s` (see `prob_winThreshold`). -/
noncomputable def W (s : ℕ) : ℝ := ∑ k ∈ Ico s n, p k * ∏ j ∈ (Ico s n).erase k, (1 - p j)

/-- The odds threshold: the largest `s ≤ n` with `R p n s ≥ 1`, or `0` if there is none. -/
noncomputable def oddsThreshold : ℕ := Nat.findGreatest (fun s ↦ 1 ≤ R p n s) n

variable {p n}

/-! ## Algebra of `Q`, `R` and `W` -/

lemma Q_succ {s : ℕ} (hs : s < n) : Q p n s = (1 - p s) * Q p n (s + 1) :=
  prod_eq_prod_Ico_succ_bot hs _

lemma R_succ {s : ℕ} (hs : s < n) : R p n s = r p s + R p n (s + 1) :=
  sum_eq_sum_Ico_succ_bot hs _

/-- The recursion behind the theorem: either the success at `s` is the only one from `s` on,
or `s` fails and exactly one success comes later. -/
lemma W_succ {s : ℕ} (hs : s < n) :
    W p n s = p s * Q p n (s + 1) + (1 - p s) * W p n (s + 1) := by
  unfold W Q
  rw [sum_eq_sum_Ico_succ_bot hs]
  congr 1
  · have h : (Ico s n).erase s = Ico (s + 1) n := by
      ext j; simp only [mem_erase, mem_Ico]; omega
    rw [h]
  · rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Ico] at hk
    have h : (Ico s n).erase k = insert s ((Ico (s + 1) n).erase k) := by
      ext j; simp only [mem_erase, mem_Ico, mem_insert]; omega
    rw [h, prod_insert (by simp)]
    ring

lemma r_nonneg (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (k : ℕ) : 0 ≤ r p k :=
  div_nonneg (h0 k) (sub_nonneg.mpr (h1 k))

lemma W_nonneg (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (s : ℕ) : 0 ≤ W p n s :=
  sum_nonneg fun k _ ↦ mul_nonneg (h0 k) (prod_nonneg fun j _ ↦ sub_nonneg.mpr (h1 j))

lemma W_of_le {s : ℕ} (hs : n ≤ s) : W p n s = 0 := by
  simp [W, Ico_eq_empty_of_le hs]

lemma Q_pos (hlt : ∀ k, 1 ≤ k → p k < 1) {s : ℕ} (hs : 1 ≤ s) : 0 < Q p n s :=
  prod_pos fun j hj ↦ sub_pos.mpr (hlt j (by rw [mem_Ico] at hj; omega))

/-- The tail sum of the odds can only shrink as the threshold moves right. -/
lemma R_antitone (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {s t : ℕ} (hst : s ≤ t) :
    R p n t ≤ R p n s :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hst) fun j _ _ ↦ r_nonneg h0 h1 j

/-- **Odds form.** If no event from `s` on is certain, then
`W = (∏ (1 - p j)) · (∑ r j)`. -/
theorem W_eq_Q_mul_R {s : ℕ} (hq : ∀ j ∈ Ico s n, p j < 1) :
    W p n s = Q p n s * R p n s := by
  unfold W Q R
  rw [mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← mul_prod_erase (Ico s n) (fun j ↦ 1 - p j) hk]
  have hk' : 1 - p k ≠ 0 := (sub_pos.mpr (hq k hk)).ne'
  have h : (1 - p k) * r p k = p k := by unfold r; field_simp
  rw [mul_right_comm, h]

/-- Moving the threshold from `s` to `s + 1` changes the win probability by
`p s · Q (s + 1) · (1 - R (s + 1))`. -/
lemma W_sub_W_succ (hlt : ∀ k, 1 ≤ k → p k < 1) {s : ℕ} (hs : s < n) :
    W p n s - W p n (s + 1) = p s * Q p n (s + 1) * (1 - R p n (s + 1)) := by
  rw [W_succ hs, W_eq_Q_mul_R fun j hj ↦ hlt j (by rw [mem_Ico] at hj; omega)]
  ring

/-! ## The odds threshold is the best threshold -/

lemma oddsThreshold_le : oddsThreshold p n ≤ n := Nat.findGreatest_le n

/-- Below the odds threshold, moving the threshold right does not hurt. -/
lemma W_le_W_succ (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) (hlt : ∀ k, 1 ≤ k → p k < 1)
    {s : ℕ} (hs : s + 1 ≤ oddsThreshold p n) : W p n s ≤ W p n (s + 1) := by
  have hn : s < n := by have := oddsThreshold_le (p := p) (n := n); omega
  have hm : 1 ≤ R p n (oddsThreshold p n) :=
    Nat.findGreatest_of_ne_zero (P := fun s ↦ 1 ≤ R p n s) rfl (by omega)
  have hR : 1 ≤ R p n (s + 1) := hm.trans (R_antitone h0 h1 hs)
  have hd := W_sub_W_succ hlt hn
  have : p s * Q p n (s + 1) * (1 - R p n (s + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h0 s) (Q_pos hlt (by omega)).le)
      (by linarith)
  linarith

/-- From the odds threshold on, moving the threshold right does not help. -/
lemma W_succ_le_W (h0 : ∀ k, 0 ≤ p k) (hlt : ∀ k, 1 ≤ k → p k < 1)
    {s : ℕ} (hs : oddsThreshold p n ≤ s) (hn : s < n) : W p n (s + 1) ≤ W p n s := by
  have hnot : ¬ (1 ≤ R p n (s + 1)) :=
    Nat.findGreatest_is_greatest (P := fun s ↦ 1 ≤ R p n s) (n := n)
      (by unfold oddsThreshold at hs; omega) (by omega)
  have hR : R p n (s + 1) < 1 := not_le.mp hnot
  have hd := W_sub_W_succ hlt hn
  have : 0 ≤ p s * Q p n (s + 1) * (1 - R p n (s + 1)) :=
    mul_nonneg (mul_nonneg (h0 s) (Q_pos hlt (by omega)).le) (by linarith)
  linarith

/-- **Bruss's odds theorem, threshold form.** No threshold rule wins more often than the one
with the odds threshold. -/
theorem W_le_W_oddsThreshold (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (s : ℕ) : W p n s ≤ W p n (oddsThreshold p n) := by
  rcases le_total s (oddsThreshold p n) with h | h
  · have key : ∀ k, s + k ≤ oddsThreshold p n → W p n s ≤ W p n (s + k) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        exact (ih (by omega)).trans (W_le_W_succ h0 h1 hlt (s := s + k) (by omega))
    have := key (oddsThreshold p n - s) (by omega)
    rwa [show s + (oddsThreshold p n - s) = oddsThreshold p n by omega] at this
  · have key : ∀ k, W p n (oddsThreshold p n + k) ≤ W p n (oddsThreshold p n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : oddsThreshold p n + k < n
        · exact (W_succ_le_W h0 hlt (s := oddsThreshold p n + k) (by omega) hk).trans ih
        · rw [W_of_le (by omega)]
          exact W_nonneg h0 h1 _
    have := key (s - oddsThreshold p n)
    rwa [show oddsThreshold p n + (s - oddsThreshold p n) = s by omega] at this

/-! ## The probability model -/

section Model

variable (p n)

/-- The probability of the outcome `ω` (`ω k = true` means event `k` happened) when the
events are independent. -/
noncomputable def weight (ω : Fin n → Bool) : ℝ := ∏ i, if ω i then p i else 1 - p i

open Classical in
/-- The probability of an event, a set of outcomes. -/
noncomputable def prob (E : (Fin n → Bool) → Prop) : ℝ :=
  ∑ ω, if E ω then weight p n ω else 0

/-- The threshold rule with threshold `s` wins on `ω`: it stops at the first success at index
`s` or later, at some `i`, and there is no success after `i`. -/
def winThreshold (s : ℕ) (ω : Fin n → Bool) : Prop :=
  ∃ i : Fin n, s ≤ i.val ∧ ω i = true ∧ (∀ j : Fin n, s ≤ j.val → j < i → ω j = false) ∧
    ∀ j : Fin n, i < j → ω j = false

/-- From index `s` on, the only success is at `i`. -/
def onlyAt (s : ℕ) (i : Fin n) (ω : Fin n → Bool) : Prop :=
  ω i = true ∧ ∀ j : Fin n, s ≤ j.val → j ≠ i → ω j = false

variable {p n}

/-- The outcome weights add up to one, so `prob` is a probability. -/
theorem sum_weight : ∑ ω, weight p n ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if b then p i else 1 - p i)]
  simp

lemma winThreshold_iff {s : ℕ} {ω : Fin n → Bool} :
    winThreshold n s ω ↔ ∃ i : Fin n, s ≤ i.val ∧ onlyAt n s i ω := by
  constructor
  · rintro ⟨i, hi, hωi, hbefore, hafter⟩
    refine ⟨i, hi, hωi, fun j hj hji ↦ ?_⟩
    rcases lt_or_gt_of_ne hji with h | h
    · exact hbefore j hj h
    · exact hafter j h
  · rintro ⟨i, hi, hωi, honly⟩
    refine ⟨i, hi, hωi, fun j hj hji ↦ honly j hj hji.ne, fun j hji ↦ ?_⟩
    exact honly j (hi.trans (Fin.lt_def.mp hji).le) hji.ne'

lemma onlyAt_unique {s : ℕ} {ω : Fin n → Bool} {i i' : Fin n} (hi : onlyAt n s i ω)
    (hi' : onlyAt n s i' ω) (hsi' : s ≤ i'.val) : i' = i := by
  by_contra h
  have := hi.2 i' hsi' h
  rw [hi'.1] at this
  exact Bool.noConfusion this

/-- The probability that, from index `s` on, the only success is at `i`. -/
lemma prob_onlyAt (s : ℕ) (i : Fin n) :
    prob p n (onlyAt n s i) = p i * ∏ j ∈ (Ico s n).erase i, (1 - p j) := by
  classical
  -- The event is a product of one constraint per coordinate.
  let g : Fin n → Bool → ℝ := fun j b ↦
    if (j = i → b = true) ∧ (s ≤ j.val → j ≠ i → b = false) then
      (if b then p j else 1 - p j) else 0
  have hpt : ∀ ω : Fin n → Bool,
      (if onlyAt n s i ω then weight p n ω else 0) = ∏ j, g j (ω j) := by
    intro ω
    simp only [g]
    rw [Fintype.prod_ite_zero]
    have hiff : (∀ j, (j = i → ω j = true) ∧ (s ≤ j.val → j ≠ i → ω j = false)) ↔
        onlyAt n s i ω :=
      ⟨fun h ↦ ⟨(h i).1 rfl, fun j hj hji ↦ (h j).2 hj hji⟩,
        fun h j ↦ ⟨fun hji ↦ by subst hji; exact h.1, fun hj hji ↦ h.2 j hj hji⟩⟩
    by_cases ho : onlyAt n s i ω
    · rw [ite_eq_left ho, ite_eq_left (hiff.2 ho)]
      rfl
    · rw [ite_eq_right ho, ite_eq_right fun h ↦ ho (hiff.1 h)]
  -- Each coordinate sums to `p i`, `1 - p j` or `1`.
  let h' : ℕ → ℝ := fun k ↦ if k = i.val then p k else if s ≤ k then 1 - p k else 1
  have hcoord : ∀ j : Fin n, ∑ b, g j b = h' j.val := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hji : j = i
    · subst hji
      simp [g, h']
    · have hji' : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
      by_cases hs : s ≤ j.val
      · simp [g, h', hji, hji', hs]
      · simp [g, h', hji, hji', hs]
  unfold prob
  rw [sum_congr rfl fun ω _ ↦ hpt ω, ← Fintype.prod_sum g]
  rw [prod_congr rfl fun j _ ↦ hcoord j, Fin.prod_univ_eq_prod_range h' n,
    ← mul_prod_erase (range n) h' (mem_range.mpr i.isLt)]
  congr 1
  · simp [h']
  · rw [prod_congr rfl fun k hk ↦ (ite_eq_right (mem_erase.mp hk).1 : h' k = _), ← prod_filter]
    congr 1
    ext k
    simp only [mem_filter, mem_erase, mem_range, mem_Ico]
    omega

/-- **The win probability of a threshold rule** is the probability of exactly one success from
the threshold on. -/
theorem prob_winThreshold (s : ℕ) : prob p n (winThreshold n s) = W p n s := by
  classical
  -- Winning splits into the disjoint events "the only success from `s` on is at `i`".
  have hpt : ∀ ω : Fin n → Bool, (if winThreshold n s ω then weight p n ω else 0) =
      ∑ i : Fin n, if s ≤ i.val then (if onlyAt n s i ω then weight p n ω else 0) else 0 := by
    intro ω
    by_cases hw : winThreshold n s ω
    · rw [ite_eq_left hw]
      obtain ⟨i, hi, ho⟩ := winThreshold_iff.mp hw
      rw [sum_eq_single i]
      · rw [ite_eq_left hi, ite_eq_left ho]
      · intro j _ hji
        by_cases hj : s ≤ j.val
        · rw [ite_eq_left hj, ite_eq_right fun hoj ↦ hji (onlyAt_unique ho hoj hj)]
        · rw [ite_eq_right hj]
      · exact fun h ↦ absurd (mem_univ i) h
    · rw [ite_eq_right hw]
      symm
      refine sum_eq_zero fun i _ ↦ ?_
      by_cases hi : s ≤ i.val
      · rw [ite_eq_left hi, ite_eq_right fun ho ↦ hw (winThreshold_iff.mpr ⟨i, hi, ho⟩)]
      · rw [ite_eq_right hi]
  have hsplit : prob p n (winThreshold n s) =
      ∑ i : Fin n, if s ≤ i.val then prob p n (onlyAt n s i) else 0 := by
    unfold prob
    rw [sum_congr rfl fun ω _ ↦ hpt ω, sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s ≤ i.val
    · simp only [ite_eq_left hi]
    · simp only [ite_eq_right hi, sum_const_zero]
  rw [hsplit]
  simp only [prob_onlyAt]
  let F : ℕ → ℝ := fun k ↦ if s ≤ k then p k * ∏ j ∈ (Ico s n).erase k, (1 - p j) else 0
  rw [show (∑ i : Fin n, if s ≤ i.val then p i * ∏ j ∈ (Ico s n).erase i, (1 - p j) else 0)
      = ∑ i : Fin n, F i from rfl, Fin.sum_univ_eq_sum_range F n]
  simp only [F]
  rw [← sum_filter]
  unfold W
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- **Bruss's odds theorem for threshold rules**, in the probability model: the threshold rule
with the odds threshold wins at least as often as any other threshold rule. -/
theorem prob_winThreshold_le_oddsThreshold (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (s : ℕ) :
    prob p n (winThreshold n s) ≤ prob p n (winThreshold n (oddsThreshold p n)) := by
  rw [prob_winThreshold, prob_winThreshold]
  exact W_le_W_oddsThreshold h0 h1 hlt s

end Model

/-! ## Optimality over all stopping rules -/

section Rules

/-- A stopping rule for `n` events: `rule i ω` says whether to stop at index `i`, if event
`i` happened. -/
abbrev StopRule (n : ℕ) := Fin n → (Fin n → Bool) → Prop

/-- A rule is *adapted* if its decision at index `i` depends only on the outcomes of the events
`0, …, i`: it cannot see the future. -/
def Adapted {n : ℕ} (rule : StopRule n) : Prop :=
  ∀ i ω ω', (∀ j, j ≤ i → ω j = ω' j) → (rule i ω ↔ rule i ω')

/-- The rule stops at `i`: event `i` happened, the rule says stop, and it has not stopped
before. -/
def StopsAt {n : ℕ} (rule : StopRule n) (i : Fin n) (ω : Fin n → Bool) : Prop :=
  ω i = true ∧ rule i ω ∧ ∀ j, j < i → ¬ (ω j = true ∧ rule j ω)

/-- The rule wins: it stops at a success, and no success comes later. -/
def Wins {n : ℕ} (rule : StopRule n) (ω : Fin n → Bool) : Prop :=
  ∃ i, StopsAt rule i ω ∧ ∀ j, i < j → ω j = false

/-- The threshold rule: stop at the first success at index `s` or later. -/
def thresholdRule (n s : ℕ) : StopRule n := fun i _ ↦ s ≤ i.val

/-- No event happens. -/
def NoSuccess (n : ℕ) (ω : Fin n → Bool) : Prop := ∀ j, ω j = false

lemma thresholdRule_adapted (n s : ℕ) : Adapted (thresholdRule n s) :=
  fun _ _ _ _ ↦ Iff.rfl

lemma wins_thresholdRule_iff {n s : ℕ} {ω : Fin n → Bool} :
    Wins (thresholdRule n s) ω ↔ winThreshold n s ω := by
  unfold Wins StopsAt thresholdRule winThreshold
  constructor
  · rintro ⟨i, ⟨hωi, hsi, hbefore⟩, hafter⟩
    refine ⟨i, hsi, hωi, fun j hj hji ↦ ?_, hafter⟩
    cases h : ω j
    · rfl
    · exact absurd ⟨h, hj⟩ (hbefore j hji)
  · rintro ⟨i, hsi, hωi, hbefore, hafter⟩
    exact ⟨i, ⟨hωi, hsi, fun j hji ⟨ht, hj⟩ ↦
      Bool.noConfusion ((hbefore j hj hji).symm.trans ht)⟩, hafter⟩

lemma prob_congr {p : ℕ → ℝ} {n : ℕ} {E F : (Fin n → Bool) → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob p n E = prob p n F := by
  have : E = F := funext fun ω ↦ propext (h ω)
  rw [this]

lemma prob_noSuccess {q : ℕ → ℝ} {n : ℕ} :
    prob q n (NoSuccess n) = ∏ j : Fin n, (1 - q j) := by
  classical
  let g : Fin n → Bool → ℝ := fun j b ↦ if b = false then 1 - q j else 0
  have hpt : ∀ ω : Fin n → Bool,
      (if NoSuccess n ω then weight q n ω else 0) = ∏ j, g j (ω j) := by
    intro ω
    simp only [g]
    by_cases h : NoSuccess n ω
    · rw [ite_eq_left h]
      unfold weight
      exact prod_congr rfl fun j _ ↦ by simp [h j]
    · rw [ite_eq_right h]
      unfold NoSuccess at h
      simp only [not_forall] at h
      obtain ⟨j, hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (ite_eq_right hj)).symm
  unfold prob
  rw [sum_congr rfl fun ω _ ↦ hpt ω, ← Fintype.prod_sum g]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp [g]

lemma prod_fin_eq_Q {p : ℕ → ℝ} {n : ℕ} :
    ∏ j : Fin n, (1 - p (j.val + 1)) = Q p (n + 1) 1 :=
  calc ∏ j : Fin n, (1 - p (j.val + 1)) = ∏ j ∈ range n, (1 - p (j + 1)) :=
        Fin.prod_univ_eq_prod_range (fun j ↦ 1 - p (j + 1)) n
    _ = ∏ j ∈ Ico 0 n, (1 - p (j + 1)) := by rw [range_eq_Ico]
    _ = ∏ j ∈ Ico (0 + 1) (n + 1), (1 - p j) := prod_Ico_add' (fun j ↦ 1 - p j) 0 n 1
    _ = Q p (n + 1) 1 := rfl

lemma weight_cons {p : ℕ → ℝ} {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    weight p (n + 1) (Fin.cons b ω) =
      (if b then p 0 else 1 - p 0) * weight (fun k ↦ p (k + 1)) n ω := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp

/-- Conditioning on the first event: the remaining events are independent of it. -/
lemma prob_cons {p : ℕ → ℝ} {n : ℕ} (E : (Fin (n + 1) → Bool) → Prop) :
    prob p (n + 1) E = p 0 * prob (fun k ↦ p (k + 1)) n (fun ω ↦ E (Fin.cons true ω)) +
      (1 - p 0) * prob (fun k ↦ p (k + 1)) n (fun ω ↦ E (Fin.cons false ω)) := by
  have key : ∀ f : (Fin (n + 1) → Bool) → ℝ,
      ∑ ω, f ω = ∑ b : Bool, ∑ ω : Fin n → Bool, f (Fin.cons b ω) := fun f ↦ by
    rw [← (Fin.consEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type]
    rfl
  unfold prob
  rw [key, Fintype.sum_bool, mul_sum, mul_sum]
  congr 1 <;> refine sum_congr rfl fun ω _ ↦ ?_ <;> simp only [weight_cons] <;>
    split_ifs <;> simp_all

/-- Winning, split by what happens at the first event: either the rule stops there and no
success follows, or it goes on and the rest of the rule wins on the remaining events. -/
lemma wins_cons_iff {n : ℕ} {rule : StopRule (n + 1)} {b : Bool} {ω : Fin n → Bool} :
    Wins rule (Fin.cons b ω) ↔
      ((b = true ∧ rule 0 (Fin.cons b ω)) ∧ ∀ j, ω j = false) ∨
      (¬ (b = true ∧ rule 0 (Fin.cons b ω)) ∧
        Wins (fun i ω' ↦ rule i.succ (Fin.cons b ω')) ω) := by
  constructor
  · rintro ⟨i, ⟨hωi, hri, hbefore⟩, hafter⟩
    cases i using Fin.cases with
    | zero =>
      left
      refine ⟨⟨by simpa using hωi, hri⟩, fun j ↦ ?_⟩
      simpa using hafter j.succ (Fin.succ_pos j)
    | succ i =>
      right
      refine ⟨fun h ↦ hbefore 0 (Fin.succ_pos i) (by simpa using h), i,
        ⟨by simpa using hωi, hri, fun j hji h ↦
          hbefore j.succ (Fin.succ_lt_succ_iff.mpr hji) (by simpa using h)⟩,
        fun j hij ↦ by simpa using hafter j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩
  · rintro (⟨⟨hb, hr⟩, hω⟩ | ⟨hnot, i, ⟨hωi, hri, hbefore⟩, hafter⟩)
    · refine ⟨0, ⟨by simpa using hb, hr, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩,
        fun j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact absurd hj (lt_irrefl 0)
      | succ j => simpa using hω j
    · refine ⟨i.succ, ⟨by simpa using hωi, hri, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
      · cases j using Fin.cases with
        | zero => simpa using hnot
        | succ j => exact fun h ↦ hbefore j (Fin.succ_lt_succ_iff.mp hj) (by simpa using h)
      · cases j using Fin.cases with
        | zero => exact absurd hj (Fin.not_lt_zero _)
        | succ j => simpa using hafter j (Fin.succ_lt_succ_iff.mp hj)

/-- After the first event, the rest of an adapted rule is an adapted rule. -/
lemma Adapted.sub {n : ℕ} {rule : StopRule (n + 1)} (h : Adapted rule) (b : Bool) :
    Adapted (fun i ω' ↦ rule i.succ (Fin.cons b ω') : StopRule n) := by
  intro i ω₁ ω₂ hω
  change rule i.succ (Fin.cons b ω₁) ↔ rule i.succ (Fin.cons b ω₂)
  apply h
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ j => simpa using hω j (Fin.succ_le_succ_iff.mp hj)

/-- At the first event, an adapted rule sees only that event. -/
lemma Adapted.zero {n : ℕ} {rule : StopRule (n + 1)} (h : Adapted rule) (b : Bool)
    (ω : Fin n → Bool) : rule 0 (Fin.cons b ω) ↔ rule 0 (Fin.cons b fun _ ↦ false) := by
  apply h
  intro j hj
  cases j using Fin.cases with
  | zero => simp
  | succ j => exact absurd hj (by simp)

/-- Shifting the events by one shifts the threshold by one. -/
lemma W_shift {p : ℕ → ℝ} {n : ℕ} (hlt : ∀ k, 1 ≤ k → p k < 1) (t : ℕ) :
    W (fun k ↦ p (k + 1)) n t = W p (n + 1) (t + 1) := by
  rw [W_eq_Q_mul_R fun j _ ↦ hlt (j + 1) (by omega),
    W_eq_Q_mul_R fun j hj ↦ hlt j (by rw [mem_Ico] at hj; omega)]
  have hQ : ∏ j ∈ Ico t n, (1 - p (j + 1)) = ∏ j ∈ Ico (t + 1) (n + 1), (1 - p j) :=
    prod_Ico_add' (fun j ↦ 1 - p j) t n 1
  have hR : ∑ j ∈ Ico t n, p (j + 1) / (1 - p (j + 1)) =
      ∑ j ∈ Ico (t + 1) (n + 1), p j / (1 - p j) :=
    sum_Ico_add' (fun j ↦ p j / (1 - p j)) t n 1
  simp only [Q, R, r]
  rw [hQ, hR]

/-- The inequality behind the induction step: stopping or going on at the first event cannot
beat the odds threshold. -/
lemma step_bound {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (n : ℕ) :
    p 0 * max (Q p (n + 1) 1)
          (W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n)) +
        (1 - p 0) * W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n) ≤
      W p (n + 1) (oddsThreshold p (n + 1)) := by
  have h0' : ∀ k, 0 ≤ p (k + 1) := fun k ↦ h0 (k + 1)
  have h1' : ∀ k, p (k + 1) ≤ 1 := fun k ↦ h1 (k + 1)
  have hlt' : ∀ k, 1 ≤ k → p (k + 1) < 1 := fun k _ ↦ hlt (k + 1) (by omega)
  rw [W_shift hlt]
  have hmax := W_le_W_oddsThreshold (n := n + 1) h0 h1 hlt
  have hW1 : W p (n + 1) 1 ≤ W p (n + 1) (oddsThreshold (fun k ↦ p (k + 1)) n + 1) := by
    have := W_le_W_oddsThreshold (p := fun k ↦ p (k + 1)) (n := n) h0' h1' hlt' 0
    rwa [W_shift hlt, W_shift hlt] at this
  rcases le_total (Q p (n + 1) 1)
      (W p (n + 1) (oddsThreshold (fun k ↦ p (k + 1)) n + 1)) with h | h
  · rw [max_eq_right h]
    linarith [hmax (oddsThreshold (fun k ↦ p (k + 1)) n + 1)]
  · rw [max_eq_left h]
    have hQ1 : 0 < Q p (n + 1) 1 := Q_pos hlt le_rfl
    have hR1 : R p (n + 1) 1 ≤ 1 := by
      have e := W_eq_Q_mul_R (p := p) (n := n + 1) (s := 1)
        fun j hj ↦ hlt j (by rw [mem_Ico] at hj; omega)
      have : Q p (n + 1) 1 * R p (n + 1) 1 ≤ Q p (n + 1) 1 * 1 := by
        rw [← e, mul_one]
        exact hW1.trans h
      exact le_of_mul_le_mul_left this hQ1
    -- With `R 1 ≤ 1`, the win probability only falls from threshold `1` on.
    have hdec : ∀ k, W p (n + 1) (1 + k) ≤ W p (n + 1) 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        by_cases hk : 1 + k < n + 1
        · have hd := W_sub_W_succ hlt hk
          have hR : R p (n + 1) (1 + k + 1) ≤ 1 := (R_antitone h0 h1 (by omega)).trans hR1
          have : 0 ≤ p (1 + k) * Q p (n + 1) (1 + k + 1) * (1 - R p (n + 1) (1 + k + 1)) :=
            mul_nonneg (mul_nonneg (h0 _) (Q_pos hlt (by omega)).le) (by linarith)
          rw [show 1 + (k + 1) = 1 + k + 1 by omega]
          linarith
        · rw [W_of_le (by omega)]
          exact W_nonneg h0 h1 _
    have hle : W p (n + 1) (oddsThreshold (fun k ↦ p (k + 1)) n + 1) ≤ W p (n + 1) 1 := by
      have := hdec (oddsThreshold (fun k ↦ p (k + 1)) n)
      rwa [show 1 + oddsThreshold (fun k ↦ p (k + 1)) n =
        oddsThreshold (fun k ↦ p (k + 1)) n + 1 by omega] at this
    have hW0 := W_succ (p := p) (n := n + 1) (s := 0) (by omega)
    simp only [zero_add] at hW0
    have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (h1 0))
    linarith [hmax 0]

/-- **No stopping rule beats the odds threshold.** Every adapted rule wins with probability at
most `W p n (oddsThreshold p n)`. -/
theorem prob_wins_le (n : ℕ) : ∀ (p : ℕ → ℝ), (∀ k, 0 ≤ p k) → (∀ k, p k ≤ 1) →
    (∀ k, 1 ≤ k → p k < 1) → ∀ rule : StopRule n, Adapted rule →
      prob p n (Wins rule) ≤ W p n (oddsThreshold p n) := by
  induction n with
  | zero =>
    intro p h0 h1 _ rule _
    have : prob p 0 (Wins rule) = 0 := by
      unfold prob
      exact sum_eq_zero fun ω _ ↦ ite_eq_right fun ⟨i, _⟩ ↦ i.elim0
    rw [this]
    exact W_nonneg h0 h1 _
  | succ n ih =>
    intro p h0 h1 hlt rule hrule
    have h0' : ∀ k, 0 ≤ p (k + 1) := fun k ↦ h0 (k + 1)
    have h1' : ∀ k, p (k + 1) ≤ 1 := fun k ↦ h1 (k + 1)
    have hlt' : ∀ k, 1 ≤ k → p (k + 1) < 1 := fun k _ ↦ hlt (k + 1) (by omega)
    -- If the first event happens, stopping there wins exactly when nothing follows.
    have hT : prob (fun k ↦ p (k + 1)) n (fun ω ↦ Wins rule (Fin.cons true ω)) ≤
        max (Q p (n + 1) 1)
          (W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n)) := by
      by_cases hc : rule 0 (Fin.cons true fun _ ↦ false)
      · have e : prob (fun k ↦ p (k + 1)) n (fun ω ↦ Wins rule (Fin.cons true ω)) =
            prob (fun k ↦ p (k + 1)) n (NoSuccess n) := prob_congr fun ω ↦ by
          have hr := (hrule.zero true ω).mpr hc
          rw [wins_cons_iff]
          unfold NoSuccess
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h
            · exact absurd ⟨rfl, hr⟩ h
          · exact fun h ↦ Or.inl ⟨⟨rfl, hr⟩, h⟩
        rw [e, prob_noSuccess]
        exact prod_fin_eq_Q.le.trans (le_max_left _ _)
      · have e : prob (fun k ↦ p (k + 1)) n (fun ω ↦ Wins rule (Fin.cons true ω)) =
            prob (fun k ↦ p (k + 1)) n
              (Wins (fun i ω' ↦ rule i.succ (Fin.cons true ω'))) := prob_congr fun ω ↦ by
          have hr : ¬ rule 0 (Fin.cons true ω) := fun h ↦ hc ((hrule.zero true ω).mp h)
          rw [wins_cons_iff]
          constructor
          · rintro (⟨⟨_, h⟩, _⟩ | ⟨_, h⟩)
            · exact absurd h hr
            · exact h
          · exact fun h ↦ Or.inr ⟨fun ⟨_, h'⟩ ↦ hr h', h⟩
        rw [e]
        exact (ih _ h0' h1' hlt' _ (hrule.sub true)).trans (le_max_right _ _)
    -- If it does not happen, the rule cannot stop there.
    have hF : prob (fun k ↦ p (k + 1)) n (fun ω ↦ Wins rule (Fin.cons false ω)) ≤
        W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n) := by
      have e : prob (fun k ↦ p (k + 1)) n (fun ω ↦ Wins rule (Fin.cons false ω)) =
          prob (fun k ↦ p (k + 1)) n
            (Wins (fun i ω' ↦ rule i.succ (Fin.cons false ω'))) := prob_congr fun ω ↦ by
        rw [wins_cons_iff]
        constructor
        · rintro (⟨⟨h, _⟩, _⟩ | ⟨_, h⟩)
          · exact absurd h Bool.false_ne_true
          · exact h
        · exact fun h ↦ Or.inr ⟨fun ⟨h', _⟩ ↦ absurd h' Bool.false_ne_true, h⟩
      rw [e]
      exact ih _ h0' h1' hlt' _ (hrule.sub false)
    rw [prob_cons]
    calc _ ≤ p 0 * max (Q p (n + 1) 1)
              (W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n)) +
            (1 - p 0) * W (fun k ↦ p (k + 1)) n (oddsThreshold (fun k ↦ p (k + 1)) n) :=
          add_le_add (mul_le_mul_of_nonneg_left hT (h0 0))
            (mul_le_mul_of_nonneg_left hF (sub_nonneg.mpr (h1 0)))
      _ ≤ _ := step_bound h0 h1 hlt n

/-- **Bruss's odds theorem.** Among all stopping rules that cannot see the future, the threshold
rule with the odds threshold wins most often. -/
theorem odds_theorem {p : ℕ → ℝ} {n : ℕ} (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1)
    (hlt : ∀ k, 1 ≤ k → p k < 1) (rule : StopRule n) (hrule : Adapted rule) :
    prob p n (Wins rule) ≤ prob p n (Wins (thresholdRule n (oddsThreshold p n))) :=
  calc prob p n (Wins rule) ≤ W p n (oddsThreshold p n) := prob_wins_le n p h0 h1 hlt rule hrule
    _ = prob p n (winThreshold n (oddsThreshold p n)) := (prob_winThreshold _).symm
    _ = prob p n (Wins (thresholdRule n (oddsThreshold p n))) :=
      (prob_congr fun _ ↦ wins_thresholdRule_iff).symm

/-- The optimal win probability, in odds form: if no event from the odds threshold on is
certain, it is `(∏_{j ≥ s*} (1 - p j)) · (∑_{j ≥ s*} r j)`. -/
theorem odds_theorem_value {p : ℕ → ℝ} {n : ℕ}
    (hq : ∀ j ∈ Ico (oddsThreshold p n) n, p j < 1) :
    prob p n (Wins (thresholdRule n (oddsThreshold p n))) =
      Q p n (oddsThreshold p n) * R p n (oddsThreshold p n) := by
  rw [prob_congr fun _ ↦ wins_thresholdRule_iff, prob_winThreshold, W_eq_Q_mul_R hq]

end Rules

end Secretary.Odds
