/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Permutations

/-!
# The threshold rule is optimal among all rules that see the relative ranks

Theorem 3.1 is proved inside the Markov chain, where a strategy only sees the current state.
In the secretary problem itself the interviewer sees the relative ranks of every item so far
and could use that whole history. This file shows that the history does not help.

A *stopping rule* `S` is a family of events: `S k` means "stop at position `k`" (time `k + 1`).
The rule is *adapted* if `S k` depends only on the relative order of the first `k + 1` items
(`Local (k + 1) (S k)`). It stops at the first `k` for which `S k` holds, and it wins if the
item there is the best one.

* `prob_wins_le`: every adapted rule wins with probability at most `v(1)`;
* `prob_wins_threshold`: for `s ≥ 1`, the rule "stop at the first candidate at time `> s`"
  wins with probability `(s/n) H(s)`; for `s = 0` it takes the first item and wins with
  probability `1/n` (`prob_wins_threshold_zero`); for `s ≤ n` both are the value
  `winProb n s` from the chain (`prob_wins_threshold_eq_winProb`);
* `threshold_optimal`: so the rule with threshold `t*` wins with probability exactly `v(1)`,
  and no adapted rule does better.
-/

open Finset Equiv
open scoped Nat

namespace Secretary

/-- A stopping rule: `S k m σ` says that, on a ranking `σ` of `m` items, the rule would stop at
position `k` (time `k + 1`) if it had not stopped before. -/
abbrev Rule := ℕ → ∀ m, Perm (Fin m) → Prop

/-- A rule is adapted if the decision at position `k` depends only on the relative order of the
first `k + 1` items. -/
def Adapted (S : Rule) : Prop := ∀ k, Local (k + 1) (S k)

/-- Started at position `k`, the rule first stops at a position `j ≥ k` that holds the best
item. -/
def WinsFrom (S : Rule) (k : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ j, k ≤ j ∧ IsBest σ j ∧ S j n σ ∧ ∀ i, k ≤ i → i < j → ¬ S i n σ

/-! ### Counting helpers -/

lemma Local.mono {a b : ℕ} {A : ∀ n, Perm (Fin n) → Prop} (h : Local a A) (hab : a ≤ b) :
    Local b A := fun m hm σ => h m (hab.trans hm) σ

lemma N_false (n : ℕ) : N n (fun _ => False) = 0 := by simp [N]

lemma N_mono {n : ℕ} {E F : Perm (Fin n) → Prop} (h : ∀ σ, E σ → F σ) : N n E ≤ N n F := by
  classical
  simp only [N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_le_card fun σ hσ => by
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact h σ hσ

/-- The union bound. -/
lemma N_le_sum {n : ℕ} {ι : Type*} [Fintype ι] (E : Perm (Fin n) → Prop)
    (F : ι → Perm (Fin n) → Prop) (h : ∀ σ, E σ → ∃ i, F i σ) :
    N n E ≤ ∑ i, N n (F i) := by
  classical
  simp only [N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(univ.filter E) ≤ #(univ.biUnion fun i => univ.filter (F i)) := by
        apply card_le_card
        intro σ hσ
        simp only [mem_filter, mem_univ, true_and] at hσ
        obtain ⟨i, hi⟩ := h σ hσ
        exact mem_biUnion.mpr ⟨i, mem_univ _, by simpa using hi⟩
    _ ≤ ∑ i, #(univ.filter (F i)) := card_biUnion_le

/-- Counting a disjoint union. -/
lemma N_eq_sum {n : ℕ} {ι : Type*} [Fintype ι] (E : Perm (Fin n) → Prop)
    (F : ι → Perm (Fin n) → Prop) (hcov : ∀ σ, E σ ↔ ∃ i, F i σ)
    (hdisj : ∀ σ i j, F i σ → F j σ → i = j) :
    N n E = ∑ i, N n (F i) := by
  classical
  simp only [N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← card_biUnion]
  · congr 1
    ext σ
    simp [hcov]
  · intro i _ j _ hij
    change Disjoint (univ.filter (F i)) (univ.filter (F j))
    rw [Finset.disjoint_left]
    intro σ hi hj
    simp only [mem_filter, mem_univ, true_and] at hi hj
    exact hij (hdisj σ i j hi hj)

lemma isCand_of_isBest {n : ℕ} {σ : Perm (Fin n)} {k : ℕ} (h : IsBest σ k) : IsCand σ k :=
  ((isBest_iff σ k).mp h).1

lemma isCand_zero {n : ℕ} (σ : Perm (Fin n)) (hn : 0 < n) : IsCand σ 0 :=
  ⟨hn, fun j hj => le_of_eq (congrArg σ (Fin.ext (by simp only; omega)))⟩

/-! ### Every adapted rule wins with probability at most `v(1)` -/

/-- If the rule has not stopped at the candidate `k` but still wins, then it wins from the next
candidate `k'`, and it does not stop strictly between `k` and `k'`. -/
lemma winsFrom_next {S : Rule} {n k : ℕ} {σ : Perm (Fin n)} (hw : WinsFrom S k σ)
    (hs : ¬ S k n σ) :
    ∃ k' : Fin n, k < (k' : ℕ) ∧ NextCand σ k k' ∧
      (∀ i, k < i → i < (k' : ℕ) → ¬ S i n σ) ∧ WinsFrom S k' σ := by
  classical
  obtain ⟨j, hkj, hbest, hsj, hfirst⟩ := hw
  have hkj' : k < j := by
    rcases eq_or_lt_of_le hkj with rfl | h
    · exact absurd hsj hs
    · exact h
  have hex : ∃ c, k < c ∧ IsCand σ c := ⟨j, hkj', isCand_of_isBest hbest⟩
  obtain ⟨c, hc, hcmin⟩ : ∃ c, (k < c ∧ IsCand σ c) ∧ ∀ i < c, ¬ (k < i ∧ IsCand σ i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hcj : c ≤ j := by
    by_contra h
    push Not at h
    exact hcmin j h ⟨hkj', isCand_of_isBest hbest⟩
  refine ⟨⟨c, hc.2.lt⟩, ?_⟩
  dsimp only
  exact ⟨hc.1, ⟨hc.2, fun i hki hic hci => hcmin i hic ⟨hki, hci⟩⟩,
    fun i hki hic => hfirst i hki.le (by omega),
    ⟨j, hcj, hbest, hsj, fun i hci hij => hfirst i (by omega) hij⟩⟩

/-- `A` holds, the rule did not stop at `k`, the next candidate is `j`, and the rule does not
stop strictly between. -/
def Gap (S : Rule) (A : ∀ m, Perm (Fin m) → Prop) (k j : ℕ) : ∀ m, Perm (Fin m) → Prop :=
  fun m σ => (A m σ ∧ ¬ S k m σ) ∧ NextCand σ k j ∧ ∀ i, k < i → i < j → ¬ S i m σ

lemma local_gap {S : Rule} (hS : Adapted S) {A : ∀ m, Perm (Fin m) → Prop} {k j : ℕ}
    (hA : Local (k + 1) A) (hkj : k < j) : Local (j + 1) (Gap S A k j) := fun m hm σ => by
  change ((A (m + 1) σ ∧ ¬ S k (m + 1) σ) ∧ NextCand σ k j ∧
      ∀ i, k < i → i < j → ¬ S i (m + 1) σ) ↔
    ((A m (res σ) ∧ ¬ S k m (res σ)) ∧ NextCand (res σ) k j ∧
      ∀ i, k < i → i < j → ¬ S i m (res σ))
  rw [hA m (by omega) σ, hS k m (by omega) σ, nextCand_iff_res σ (by omega)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hki hij => by rw [← hS i m (by omega) σ]; exact h3 i hki hij⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun i hki hij => by rw [hS i m (by omega) σ]; exact h3 i hki hij⟩

/-- **Backward induction over all adapted rules.** Whatever is known about the first `k + 1`
items (an event `A` that depends only on their relative order and makes item `k + 1` a
candidate), the rule wins from there with probability at most `v(k + 1)`. -/
theorem N_winsFrom_le {S : Rule} (hS : Adapted S) (n : ℕ) :
    ∀ k, k < n → ∀ A : ∀ m, Perm (Fin m) → Prop, Local (k + 1) A →
      (∀ σ, A n σ → IsCand σ k) →
      (N n (fun σ => A n σ ∧ WinsFrom S k σ) : ℝ) ≤ N n (A n) * v n (k + 1) := by
  intro k
  induction h : n - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
  intro hk A hA hAc
  have hAS : Local (k + 1) (fun m σ => A m σ ∧ S k m σ) := fun m hm σ => by
    change A (m + 1) σ ∧ S k (m + 1) σ ↔ A m (res σ) ∧ S k m (res σ)
    rw [hA m hm σ, hS k m hm σ]
  have hAnS : Local (k + 1) (fun m σ => A m σ ∧ ¬ S k m σ) := fun m hm σ => by
    change A (m + 1) σ ∧ ¬ S k (m + 1) σ ↔ A m (res σ) ∧ ¬ S k m (res σ)
    rw [hA m hm σ, hS k m hm σ]
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Stopping at `k`: the rule wins iff item `k + 1` is the best, probability `f(k + 1)`.
  have hstop : (N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ S k n σ) : ℝ)
      = N n (fun σ => A n σ ∧ S k n σ) * f n (k + 1) := by
    have hc : N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ S k n σ)
        = N n (fun σ => (A n σ ∧ S k n σ) ∧ NoCandAfter σ k) := by
      apply N_congr
      intro σ
      constructor
      · rintro ⟨⟨ha, j, hkj, hb, _, hfirst⟩, hs⟩
        refine ⟨⟨ha, hs⟩, ?_⟩
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact ((isBest_iff σ _).mp hb).2
        · exact absurd hs (hfirst k le_rfl hlt)
      · rintro ⟨⟨ha, hs⟩, hno⟩
        exact ⟨⟨ha, k, le_rfl, (isBest_iff σ k).mpr ⟨hAc σ ha, hno⟩, hs,
          fun i hki hik => absurd hik (not_lt.mpr hki)⟩, hs⟩
    have h1 := N_noCandAfter hAS n hk
    beta_reduce at h1
    rw [hc, f, mul_div_assoc', eq_div_iff hn.ne']
    exact_mod_cast h1
  -- Not stopping at `k`: the rule wins only from the next candidate.
  have hcont : (N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ ¬ S k n σ) : ℝ)
      ≤ N n (fun σ => A n σ ∧ ¬ S k n σ) * g n (k + 1) := by
    have hunion := N_le_sum (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ ¬ S k n σ)
      (fun (j : Fin n) σ => k < (j : ℕ) ∧ Gap S A k j n σ ∧ WinsFrom S j σ) (by
        rintro σ ⟨⟨ha, hw⟩, hs⟩
        obtain ⟨j, hkj, hnext, hgap, hwj⟩ := winsFrom_next hw hs
        exact ⟨j, hkj, ⟨⟨ha, hs⟩, hnext, hgap⟩, hwj⟩)
    have hterm : ∀ j : Fin n,
        (N n (fun σ => k < (j : ℕ) ∧ Gap S A k j n σ ∧ WinsFrom S j σ) : ℝ)
          ≤ N n (fun σ => A n σ ∧ ¬ S k n σ) *
            (if k + 1 < (j : ℕ) + 1 then p (k + 1) ((j : ℕ) + 1) * v n ((j : ℕ) + 1)
              else 0) := by
      intro j
      have hjn := j.isLt
      by_cases hkj : k < (j : ℕ)
      · rw [ite_eq_left (by omega)]
        have hB := local_gap hS hA hkj
        have hBc : ∀ σ, Gap S A k j n σ → IsCand σ j := fun σ hb => hb.2.1.1
        have hIH := ih (n - j) (by omega) j rfl hjn (Gap S A k j) hB hBc
        have hmono : N n (Gap S A k j n) ≤
            N n (fun σ => (A n σ ∧ ¬ S k n σ) ∧ NextCand σ k j) :=
          N_mono fun σ hb => ⟨hb.1, hb.2.1⟩
        have hnext := N_nextCand hkj hAnS n hjn
        beta_reduce at hnext
        have hcongr : N n (fun σ => k < (j : ℕ) ∧ Gap S A k j n σ ∧ WinsFrom S j σ)
            = N n (fun σ => Gap S A k j n σ ∧ WinsFrom S j σ) :=
          N_congr fun σ => and_iff_right hkj
        have hv : 0 ≤ v n ((j : ℕ) + 1) := (f_nonneg _ _).trans (f_le_v _ _)
        have hj0 : (0 : ℝ) < ((j : ℕ) + 1 : ℝ) * ((j : ℕ) : ℝ) := by
          have : (0 : ℝ) < (j : ℕ) := by exact_mod_cast (show 0 < (j : ℕ) by omega)
          positivity
        have hpeq : (N n (fun σ => (A n σ ∧ ¬ S k n σ) ∧ NextCand σ k j) : ℝ)
            = N n (fun σ => A n σ ∧ ¬ S k n σ) * p (k + 1) ((j : ℕ) + 1) := by
          rw [p]
          push_cast
          rw [add_sub_cancel_right, mul_div_assoc', eq_div_iff hj0.ne']
          exact_mod_cast hnext
        have hmonoR : (N n (Gap S A k j n) : ℝ) ≤
            N n (fun σ => (A n σ ∧ ¬ S k n σ) ∧ NextCand σ k j) := by exact_mod_cast hmono
        rw [hcongr]
        calc (N n (fun σ => Gap S A k j n σ ∧ WinsFrom S j σ) : ℝ)
            ≤ N n (Gap S A k j n) * v n ((j : ℕ) + 1) := hIH
          _ ≤ N n (fun σ => (A n σ ∧ ¬ S k n σ) ∧ NextCand σ k j) * v n ((j : ℕ) + 1) :=
            mul_le_mul_of_nonneg_right hmonoR hv
          _ = _ := by rw [hpeq]; ring
      · rw [ite_eq_right (by omega), mul_zero,
          N_congr (F := fun _ => False) fun σ => iff_false_intro fun h => hkj h.1, N_false]
        simp
    calc (N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ ¬ S k n σ) : ℝ)
        ≤ ∑ j : Fin n, (N n (fun σ => k < (j : ℕ) ∧ Gap S A k j n σ ∧ WinsFrom S j σ) : ℝ) := by
          exact_mod_cast hunion
      _ ≤ ∑ j : Fin n, (N n (fun σ => A n σ ∧ ¬ S k n σ) : ℝ) *
            (if k + 1 < (j : ℕ) + 1 then p (k + 1) ((j : ℕ) + 1) * v n ((j : ℕ) + 1)
              else 0) := sum_le_sum fun j _ => hterm j
      _ = N n (fun σ => A n σ ∧ ¬ S k n σ) * g n (k + 1) := by
          rw [g, ← sum_fin_ite, mul_sum]
  -- Combine the two cases.
  have hsplit := N_split (fun σ => A n σ ∧ WinsFrom S k σ) (fun σ => S k n σ)
  beta_reduce at hsplit
  have hsplitA := N_split (A n) (fun σ => S k n σ)
  beta_reduce at hsplitA
  have hW : (N n (fun σ => A n σ ∧ WinsFrom S k σ) : ℝ)
      = N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ S k n σ)
        + N n (fun σ => (A n σ ∧ WinsFrom S k σ) ∧ ¬ S k n σ) := by exact_mod_cast hsplit
  have hAR : (N n (A n) : ℝ)
      = N n (fun σ => A n σ ∧ S k n σ) + N n (fun σ => A n σ ∧ ¬ S k n σ) := by
    exact_mod_cast hsplitA
  rw [hW, hstop, hAR, add_mul]
  have h1 := mul_le_mul_of_nonneg_left (f_le_v n (k + 1))
    (Nat.cast_nonneg (α := ℝ) (N n (fun σ => A n σ ∧ S k n σ)))
  have h2 := mul_le_mul_of_nonneg_left (g_le_v n (k + 1))
    (Nat.cast_nonneg (α := ℝ) (N n (fun σ => A n σ ∧ ¬ S k n σ)))
  linarith

/-- **Every adapted rule wins with probability at most `v(1)`.** -/
theorem prob_wins_le {S : Rule} (hS : Adapted S) {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun σ => WinsFrom S 0 σ) ≤ v n 1 := by
  have h := N_winsFrom_le hS n 0 (by omega) (fun _ σ => IsCand σ 0) (local_isCand 0)
    (fun _ h => h)
  beta_reduce at h
  have hc : N n (fun σ => IsCand σ 0) = n ! := by
    have := N_isCand_mul (k := 0) n (by omega)
    simpa using this
  have hw : N n (fun σ => IsCand σ 0 ∧ WinsFrom S 0 σ) = N n (fun σ => WinsFrom S 0 σ) :=
    N_congr fun σ => and_iff_right (isCand_zero σ (by omega))
  rw [hw, hc, zero_add] at h
  unfold prob
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### The threshold rule attains `v(1)` -/

/-- The threshold rule: stop at the first candidate at position `s` or later, that is, reject
the first `s` items and then take the first candidate. -/
def thresholdRule (s : ℕ) : Rule := fun k _ σ => s ≤ k ∧ IsCand σ k

lemma adapted_thresholdRule (s : ℕ) : Adapted (thresholdRule s) := fun k m hm σ => by
  change s ≤ k ∧ IsCand σ k ↔ s ≤ k ∧ IsCand (res σ) k
  rw [isCand_iff_res σ (by omega)]

lemma sum_fin_ite_le (n s : ℕ) (F : ℕ → ℝ) :
    ∑ j : Fin n, (if s ≤ (j : ℕ) then F j else 0) = ∑ j ∈ Ico s n, F j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if s ≤ j then F j else 0) n, ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Ico]
  omega

/-- With threshold `s ≥ 1`, the rule wins when the first candidate at position `s` or later is
the best item. The probability that this candidate is at position `j` and is the best item is
`s/(n j)`. -/
lemma prob_wins_threshold_term {n s : ℕ} (hs : 1 ≤ s) (j : Fin n) (hsj : s ≤ (j : ℕ)) :
    (N n (fun σ => s ≤ (j : ℕ) ∧ NextCand σ (s - 1) j ∧ NoCandAfter σ j) : ℝ) / n !
      = (s : ℝ) / n * (1 / (j : ℕ)) := by
  have hjn := j.isLt
  have hA : Local ((j : ℕ) + 1) (fun _ σ => NextCand σ (s - 1) j) :=
    fun m hm σ => nextCand_iff_res σ (by omega)
  have h1 := N_noCandAfter hA n hjn
  beta_reduce at h1
  have h2 := N_nextCand (show s - 1 < (j : ℕ) by omega)
    (A := fun _ _ => True) (fun _ _ _ => Iff.rfl) n hjn
  beta_reduce at h2
  rw [N_congr fun σ => iff_of_eq (true_and _), N_true, Nat.sub_add_cancel hs] at h2
  have hc : N n (fun σ => s ≤ (j : ℕ) ∧ NextCand σ (s - 1) j ∧ NoCandAfter σ j)
      = N n (fun σ => NextCand σ (s - 1) j ∧ NoCandAfter σ j) :=
    N_congr fun σ => and_iff_right hsj
  rw [hc]
  have hJ : (N n (fun σ => NextCand σ (s - 1) j ∧ NoCandAfter σ j) : ℝ) * n
      = N n (fun σ => NextCand σ (s - 1) j) * ((j : ℕ) + 1 : ℝ) := by exact_mod_cast h1
  have hA' : (N n (fun σ => NextCand σ (s - 1) j) : ℝ) * (((j : ℕ) + 1 : ℝ) * (j : ℕ))
      = n ! * s := by exact_mod_cast h2
  have key : (N n (fun σ => NextCand σ (s - 1) j ∧ NoCandAfter σ j) : ℝ) * (n * (j : ℕ))
      = n ! * s := by
    linear_combination ((j : ℕ) : ℝ) * hJ + hA'
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hnj : (0 : ℝ) < n * (j : ℕ) := by
    have : (0 : ℝ) < (j : ℕ) := by exact_mod_cast (show 0 < (j : ℕ) by omega)
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  calc (N n (fun σ => NextCand σ (s - 1) j ∧ NoCandAfter σ j) : ℝ) / n !
      = (N n (fun σ => NextCand σ (s - 1) j ∧ NoCandAfter σ j) * (n * (j : ℕ))) /
          (n ! * (n * (j : ℕ))) := (mul_div_mul_right _ _ hnj.ne').symm
    _ = (n ! * s) / (n ! * (n * (j : ℕ))) := by rw [key]
    _ = s / (n * (j : ℕ)) := mul_div_mul_left _ _ hfac.ne'
    _ = (s : ℝ) / n * (1 / (j : ℕ)) := by rw [div_mul_div_comm, mul_one]

/-- **The threshold rule's win probability.** With threshold `1 ≤ s ≤ n` it is `(s/n) H(s)`,
the same value `winProb n s` as in the chain. -/
theorem prob_wins_threshold {n s : ℕ} (hs : 1 ≤ s) :
    prob n (fun σ => WinsFrom (thresholdRule s) 0 σ) = (s : ℝ) / n * H n s := by
  have hcov : ∀ σ : Perm (Fin n), WinsFrom (thresholdRule s) 0 σ ↔
      ∃ j : Fin n, s ≤ (j : ℕ) ∧ NextCand σ (s - 1) j ∧ NoCandAfter σ j := by
    intro σ
    constructor
    · rintro ⟨j, -, hb, ⟨hsj, hcj⟩, hfirst⟩
      exact ⟨⟨j, hb.1⟩, hsj,
        ⟨hcj, fun i hi hij hci => hfirst i (Nat.zero_le _) hij ⟨by omega, hci⟩⟩,
        ((isBest_iff σ j).mp hb).2⟩
    · rintro ⟨j, hsj, hnext, hno⟩
      exact ⟨j, Nat.zero_le _, (isBest_iff σ j).mpr ⟨hnext.1, hno⟩, ⟨hsj, hnext.1⟩,
        fun i _ hij ⟨hsi, hci⟩ => hnext.2 i (by omega) hij hci⟩
  have hdisj : ∀ (σ : Perm (Fin n)) (i j : Fin n),
      (s ≤ (i : ℕ) ∧ NextCand σ (s - 1) i ∧ NoCandAfter σ i) →
      (s ≤ (j : ℕ) ∧ NextCand σ (s - 1) j ∧ NoCandAfter σ j) → i = j := by
    intro σ i j hi hj
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hj.2.1.1 (hi.2.2 j h)
    · exact Fin.ext h
    · exact absurd hi.2.1.1 (hj.2.2 i h)
  have hcount := N_eq_sum _ _ hcov hdisj
  have hterm : ∀ j : Fin n,
      (N n (fun σ => s ≤ (j : ℕ) ∧ NextCand σ (s - 1) j ∧ NoCandAfter σ j) : ℝ) / n !
        = if s ≤ (j : ℕ) then (s : ℝ) / n * (1 / (j : ℕ)) else 0 := by
    intro j
    split_ifs with hsj
    · exact prob_wins_threshold_term hs j hsj
    · rw [N_congr (F := fun _ => False) fun σ => iff_false_intro fun h => hsj h.1, N_false]
      simp
  unfold prob
  rw [hcount, Nat.cast_sum, sum_div, sum_congr rfl fun j _ => hterm j,
    sum_fin_ite_le n s (fun j => (s : ℝ) / n * (1 / (j : ℝ))), ← mul_sum, H]

/-- With threshold `0` the rule takes the first item and wins with probability `1/n`. -/
theorem prob_wins_threshold_zero {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun σ => WinsFrom (thresholdRule 0) 0 σ) = 1 / n := by
  rw [← prob_isBest (k := 0) (by omega)]
  unfold prob
  congr 2
  apply N_congr
  intro σ
  constructor
  · rintro ⟨j, -, hb, -, hfirst⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hb
    · exact absurd ⟨le_rfl, isCand_zero σ (by omega)⟩ (hfirst 0 le_rfl hj)
  · intro hb
    exact ⟨0, le_rfl, hb, ⟨le_rfl, isCand_of_isBest hb⟩, fun i hi hi0 => absurd hi0 (by omega)⟩

/-- The threshold rule wins with probability `winProb n s` from the chain. -/
theorem prob_wins_threshold_eq_winProb {n s : ℕ} (hn : 1 ≤ n) (hsn : s ≤ n) :
    prob n (fun σ => WinsFrom (thresholdRule s) 0 σ) = winProb n s := by
  rw [winProb_eq hsn]
  split_ifs with h0
  · subst h0
    exact prob_wins_threshold_zero hn
  · exact prob_wins_threshold (Nat.one_le_iff_ne_zero.mpr h0)

/-- **Theorem 3.1 for all adapted rules.** Among all rules that decide using the relative ranks
seen so far, the threshold rule with threshold `t*` wins with the highest probability, and that
probability is `v(1)`. -/
theorem threshold_optimal {n : ℕ} (hn : 1 ≤ n) :
    prob n (fun σ => WinsFrom (thresholdRule (tstar n)) 0 σ) = v n 1 ∧
      ∀ S : Rule, Adapted S → prob n (fun σ => WinsFrom S 0 σ) ≤
        prob n (fun σ => WinsFrom (thresholdRule (tstar n)) 0 σ) := by
  have heq : prob n (fun σ => WinsFrom (thresholdRule (tstar n)) 0 σ) = v n 1 := by
    rw [prob_wins_threshold_eq_winProb hn (tstar_lt hn).le]
    exact u_threshold_tstar 1 le_rfl
  exact ⟨heq, fun S hS => heq ▸ prob_wins_le hS hn⟩

end Secretary
