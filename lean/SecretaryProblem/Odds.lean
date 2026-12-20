/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import Mathlib

/-!
# Bruss's odds theorem: threshold rules

There are `n` independent events, observed one at a time in the order `0, 1, …, n - 1`.
Event `k` happens (a *success*) with probability `p k`. We may stop at most once, right after
a success, and we win if that success is the last one. Bruss's odds theorem (2000) says what
to do: add up the odds `r k = p k / (1 - p k)` from the end, find the last index `s*` where
this tail sum reaches `1`, and stop at the first success from `s*` on. The win probability is
`(∏_{k ≥ s*} (1 - p k)) · (∑_{k ≥ s*} r k)`.

The secretary problem is the case `p k = 1 / (k + 1)`: event `k` is "item `k + 1` is the best
so far", and these events are independent.

This file proves the theorem for threshold rules ("stop at the first success at index `s` or
later"):

* `prob_winThreshold`: in the product model on `Fin n → Bool`, the threshold rule with
  threshold `s` wins with probability `W p n s = ∑_{k ≥ s} p k ∏_{j ≥ s, j ≠ k} (1 - p j)`,
  the probability of exactly one success from `s` on;
* `W_eq_Q_mul_R`: in odds form, `W p n s = Q p n s * R p n s`;
* `W_le_W_oddsThreshold`: no threshold beats the odds threshold `oddsThreshold p n`;
* `prob_winThreshold_le_oddsThreshold` combines the two.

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

end Secretary.Odds
