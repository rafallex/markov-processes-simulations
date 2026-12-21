/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Stopping

/-!
# The postdoc problem: picking the second best item

The same setting as the secretary problem, but now we win if the item we stop at is the
*second* best of all `n` items. Dynkin suggested the problem to Vanderbei, who named it (the
best candidate goes to Harvard); Rose (1982) and Vanderbei solved it. The optimal rule rejects
the first `⌊n/2⌋` items and then takes the first one that is second best so far. It wins with
probability `⌊n/2⌋ ⌈n/2⌉ / (n (n - 1))`, which tends to `1/4`. So the second best item is
harder to pick than the best one, where the limit is `1/e`.

Rules are the adapted rules of `Stopping.lean`: they see the relative order of all the items
so far.

* `IsSecond σ k`: the item at position `k` is the second best overall; `IsRel2 σ k`: it is the
  second best among the first `k + 1` items;
* `N_second_of_rel2`: an item that is second best at time `t` is second best overall with
  probability `t (t - 1) / (n (n - 1))`;
* `N_second_le`: for any other item that probability is at most `t (n - t) / (n (n - 1))`
  (equality holds when it is the best so far);
* `N_winsSecond_le`: backward induction over all adapted rules, with the value `bound n k`,
  which is `k (n - k)` for `k ≥ n/2` and `⌊n/2⌋ ⌈n/2⌉` before that;
* `prob_postdocRule`: the rule with threshold `s ≥ 1` wins with probability
  `s (n - s) / (n (n - 1))`;
* `postdoc_optimal`: the threshold `⌊n/2⌋` is optimal among all adapted rules;
* `tendsto_postdoc`: its win probability tends to `1/4`, which is less than `1/e`
  (`quarter_lt_inv_e`).
-/

open Finset Equiv Filter Topology
open scoped Nat

namespace Secretary

/-! ### Second best overall and second best so far -/

/-- The item at position `k` is the second best of all `n` items. -/
def IsSecond {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop := ∃ h : k < n, (σ ⟨k, h⟩ : ℕ) = 1

/-- The item at position `k` is the second best of the first `k + 1` items: exactly one
earlier item is better. -/
def IsRel2 {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ h : k < n, ∃! j : Fin n, (j : ℕ) < k ∧ σ j < σ ⟨k, h⟩

section Peel

variable {m : ℕ}

lemma isRel2_iff_res (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    IsRel2 σ k ↔ IsRel2 (res σ) k := by
  have hlt : ∀ i j : Fin m, σ i.castSucc < σ j.castSucc ↔ res σ i < res σ j := fun i j ↦ by
    rw [← not_le, ← not_le, res_le_iff]
  constructor
  · rintro ⟨h, j, ⟨hj, hσ⟩, huniq⟩
    refine ⟨hk, ⟨j, by omega⟩, ⟨hj, (hlt _ _).mp hσ⟩, fun i ⟨hi, hσi⟩ ↦ ?_⟩
    have := congrArg Fin.val (huniq i.castSucc ⟨hi, (hlt i ⟨k, hk⟩).mpr hσi⟩)
    exact Fin.ext this
  · rintro ⟨h, j, ⟨hj, hσ⟩, huniq⟩
    refine ⟨by omega, j.castSucc, ⟨hj, (hlt j ⟨k, hk⟩).mpr hσ⟩, fun i ⟨hi, hσi⟩ ↦ ?_⟩
    have := congrArg Fin.val (huniq ⟨i, by omega⟩ ⟨hi, (hlt ⟨i, by omega⟩ ⟨k, hk⟩).mp hσi⟩)
    exact Fin.ext this

lemma isRel2_last_iff (σ : Perm (Fin (m + 1))) :
    IsRel2 σ m ↔ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 1 := by
  have hlast : ∀ j : Fin (m + 1), σ j < σ (Fin.last m) → (j : ℕ) < m := fun j hj ↦ by
    have : j ≠ Fin.last m := fun e ↦ by rw [e] at hj; exact lt_irrefl _ hj
    have := Fin.val_ne_of_ne this
    rw [Fin.val_last] at this
    omega
  constructor
  · rintro ⟨h, j, ⟨-, hσ⟩, huniq⟩
    rw [show (⟨m, h⟩ : Fin (m + 1)) = Fin.last m from rfl] at hσ huniq
    -- Every rank below the last item's rank belongs to `j`.
    have hall : ∀ x : Fin (m + 1), x < σ (Fin.last m) → x = σ j := fun x hx ↦ by
      have hx' : σ (σ.symm x) < σ (Fin.last m) := by rwa [Equiv.apply_symm_apply]
      rw [← huniq _ ⟨hlast _ hx', hx'⟩, Equiv.apply_symm_apply]
    by_contra hne
    have h2 : 2 ≤ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) := by
      have : ((σ j : Fin (m + 1)) : ℕ) < (σ (Fin.last m) : Fin (m + 1)) := hσ
      omega
    have hb := (σ (Fin.last m)).isLt
    have e0 := hall ⟨0, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
    have e1 := hall ⟨1, by omega⟩ (by rw [Fin.lt_def]; simp only; omega)
    have := congrArg Fin.val (e0.trans e1.symm)
    simp at this
  · intro h1
    have hb := (σ (Fin.last m)).isLt
    have hj : σ (σ.symm ⟨0, by omega⟩) < σ (Fin.last m) := by
      rw [Equiv.apply_symm_apply, Fin.lt_def, h1]; exact Nat.one_pos
    refine ⟨by omega, σ.symm ⟨0, by omega⟩, ⟨hlast _ hj, hj⟩, fun i ⟨_, hi⟩ ↦ ?_⟩
    rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, Fin.lt_def, h1] at hi
    rw [Equiv.eq_symm_apply]
    exact Fin.ext (by simp only; omega)

/-- Adding a last item keeps the best item best unless the new one is better. -/
lemma isBest_succ_iff (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    IsBest σ k ↔ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) ≠ 0 ∧ IsBest (res σ) k := by
  rw [isBest_iff, isBest_iff, isCand_iff_res σ hk, noCandAfter_iff_res σ hk]
  tauto

/-- After adding a last item of rank `v`, position `k` holds the second best item if it held
the second best and `v ≥ 2`, or it held the best and `v = 0`. -/
lemma isSecond_succ_iff (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    IsSecond σ k ↔ (2 ≤ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) ∧ IsSecond (res σ) k) ∨
      (((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0 ∧ IsBest (res σ) k) := by
  have h := apply_castSucc σ ⟨k, hk⟩
  have hv : ((σ (⟨k, hk⟩ : Fin m).castSucc : Fin (m + 1)) : ℕ) =
      if ((res σ ⟨k, hk⟩ : Fin m) : ℕ) < (σ (Fin.last m) : Fin (m + 1))
        then ((res σ ⟨k, hk⟩ : Fin m) : ℕ) else ((res σ ⟨k, hk⟩ : Fin m) : ℕ) + 1 := by
    rw [h, Fin.succAbove]
    simp only [Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  have e1 : IsSecond σ k ↔ ((σ (⟨k, hk⟩ : Fin m).castSucc : Fin (m + 1)) : ℕ) = 1 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
  have e2 : IsSecond (res σ) k ↔ ((res σ ⟨k, hk⟩ : Fin m) : ℕ) = 1 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk, h⟩⟩
  have e3 : IsBest (res σ) k ↔ ((res σ ⟨k, hk⟩ : Fin m) : ℕ) = 0 :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk, h⟩⟩
  rw [e1, e2, e3, hv]
  split_ifs <;> omega

end Peel

lemma isSecond_last_iff {k : ℕ} (σ : Perm (Fin (k + 1))) : IsSecond σ k ↔ IsRel2 σ k := by
  rw [isRel2_last_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

lemma local_isRel2 (k : ℕ) : Local (k + 1) (fun _ σ ↦ IsRel2 σ k) :=
  fun _ hm σ ↦ isRel2_iff_res σ (by omega)

lemma Local.and {a : ℕ} {A B : ∀ n, Perm (Fin n) → Prop} (hA : Local a A) (hB : Local a B) :
    Local a (fun m σ ↦ A m σ ∧ B m σ) := fun m hm σ ↦ and_congr (hA m hm σ) (hB m hm σ)

lemma Local.not {a : ℕ} {A : ∀ n, Perm (Fin n) → Prop} (hA : Local a A) :
    Local a (fun m σ ↦ ¬ A m σ) := fun m hm σ ↦ not_congr (hA m hm σ)

/-! ### Counting -/

lemma card_val_eq_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.card {v : Fin (m + 1) // (v : ℕ) = 1} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun v ↦
    (Fin.ext_iff (a := v) (b := ⟨1, by omega⟩)).symm)]
  simp

lemma card_two_le_val (m : ℕ) : Nat.card {v : Fin (m + 1) // 2 ≤ (v : ℕ)} = m - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : (univ.filter fun v : Fin (m + 1) ↦ 2 ≤ (v : ℕ)).card = (Ico 2 (m + 1)).card := by
    refine card_bij (fun v _ ↦ (v : ℕ)) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      fun j hj ↦ ?_
    · simp only [mem_filter, mem_univ, true_and] at hv
      exact mem_Ico.mpr ⟨hv, v.isLt⟩
    · rw [mem_Ico] at hj
      exact ⟨⟨j, hj.2⟩, by simpa using hj.1, rfl⟩
  rw [h, Nat.card_Ico]
  omega

section Count

variable {k : ℕ} {A : ∀ n, Perm (Fin n) → Prop}

/-- Among rankings with `A`, an event about the relative order of the first `k` items, the
item at position `k ≥ 1` is second best so far with probability `1/(k + 1)`. -/
lemma N_rel2 (hk : 1 ≤ k) (hA : Local k A) :
    ∀ n, k + 1 ≤ n → N n (fun σ ↦ A n σ ∧ IsRel2 σ k) * (k + 1) = N n (A n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : N (k + 1) (fun σ ↦ A (k + 1) σ ∧ IsRel2 σ k) =
        N (k + 1) (fun σ ↦ ((σ (Fin.last k) : Fin (k + 1)) : ℕ) = 1 ∧ A k (res σ)) :=
      N_congr fun σ ↦ by rw [hA k le_rfl σ, isRel2_last_iff, and_comm]
    have h2 := N_peel (A k) (fun v : Fin (k + 1) ↦ (v : ℕ) = 1)
    beta_reduce at h2
    rw [h1, h2, card_val_eq_one hk, N_local_succ hA le_rfl]
    ring
  | succ m hm ih =>
    have h1 := N_local_succ ((hA.mono (Nat.le_succ k)).and (local_isRel2 k)) hm
    beta_reduce at h1
    rw [h1, N_local_succ hA (by omega), mul_assoc, ih]

/-- One more item: how the number of rankings with the second best item at `k` changes. -/
lemma N_second_succ (hA : Local (k + 1) A) {m : ℕ} (hm : k + 1 ≤ m) :
    N (m + 1) (fun σ ↦ A (m + 1) σ ∧ IsSecond σ k) =
      (m - 1) * N m (fun σ ↦ A m σ ∧ IsSecond σ k) + N m (fun σ ↦ A m σ ∧ IsBest σ k) := by
  have hs := N_split (fun σ ↦ A (m + 1) σ ∧ IsSecond σ k)
    (fun σ ↦ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0)
  have h1 : N (m + 1) (fun σ ↦ (A (m + 1) σ ∧ IsSecond σ k) ∧
        ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0) =
      N (m + 1) (fun σ ↦ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0 ∧
        (A m (res σ) ∧ IsBest (res σ) k)) := N_congr fun σ ↦ by
    rw [hA m hm σ, isSecond_succ_iff σ (by omega)]
    constructor
    · rintro ⟨⟨a, h | h⟩, h0⟩
      · omega
      · exact ⟨h0, a, h.2⟩
    · rintro ⟨h0, a, h⟩
      exact ⟨⟨a, .inr ⟨h0, h⟩⟩, h0⟩
  have h2 : N (m + 1) (fun σ ↦ (A (m + 1) σ ∧ IsSecond σ k) ∧
        ¬ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0) =
      N (m + 1) (fun σ ↦ 2 ≤ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) ∧
        (A m (res σ) ∧ IsSecond (res σ) k)) := N_congr fun σ ↦ by
    rw [hA m hm σ, isSecond_succ_iff σ (by omega)]
    constructor
    · rintro ⟨⟨a, h | h⟩, h0⟩
      · exact ⟨h.1, a, h.2⟩
      · exact absurd h.1 h0
    · rintro ⟨h0, a, h⟩
      exact ⟨⟨a, .inl ⟨h0, h⟩⟩, by omega⟩
  have p1 := N_peel (fun π ↦ A m π ∧ IsBest π k) (fun v : Fin (m + 1) ↦ (v : ℕ) = 0)
  have p2 := N_peel (fun π ↦ A m π ∧ IsSecond π k) (fun v : Fin (m + 1) ↦ 2 ≤ (v : ℕ))
  beta_reduce at hs p1 p2
  rw [hs, h1, h2, p1, p2, card_val_eq_zero, card_two_le_val, one_mul, add_comm]

/-- **Second best so far.** Such an item at time `t = k + 1` is the second best of all `n`
with probability `t (t - 1) / (n (n - 1))`, whatever else is known about the first `t`
items. -/
theorem N_second_of_rel2 (hA : Local (k + 1) A) (h2 : ∀ n σ, A n σ → IsRel2 σ k) :
    ∀ n, k + 1 ≤ n → (N n (fun σ ↦ A n σ ∧ IsSecond σ k) : ℝ) * (n * (n - 1)) =
      N n (A n) * ((k + 1) * k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [N_congr fun σ ↦ and_iff_left_of_imp fun h ↦ (isSecond_last_iff σ).mpr (h2 _ σ h)]
    push_cast; ring
  | succ m hm ih =>
    -- Such an item is not a candidate, so it is never the best.
    have h0 : N m (fun σ ↦ A m σ ∧ IsBest σ k) = 0 := by
      rw [← N_false m]
      refine N_congr fun σ ↦ iff_false_intro fun ⟨ha, hb⟩ ↦ ?_
      obtain ⟨hkm, j, ⟨hj, hσ⟩, -⟩ := h2 m σ ha
      exact absurd ((isCand_of_isBest hb).2 j hj.le) (not_le.mpr hσ)
    rw [N_second_succ hA hm, h0, add_zero, N_local_succ hA hm]
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast
    rw [hm1]
    linear_combination ((m : ℝ) + 1) * ih

/-- **Any other item.** If the item at time `t = k + 1` is not second best so far, it is the
second best of all `n` with probability at most `t (n - t) / (n (n - 1))`. -/
theorem N_second_le (hA : Local (k + 1) A) (h2 : ∀ n σ, A n σ → ¬ IsRel2 σ k) :
    ∀ n, k + 1 ≤ n → (N n (fun σ ↦ A n σ ∧ IsSecond σ k) : ℝ) * (n * (n - 1)) ≤
      N n (A n) * ((k + 1) * (n - (k + 1))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have : N (k + 1) (fun σ ↦ A (k + 1) σ ∧ IsSecond σ k) = 0 := by
      rw [← N_false (k + 1)]
      exact N_congr fun σ ↦ iff_false_intro fun ⟨ha, hs⟩ ↦
        h2 _ σ ha ((isSecond_last_iff σ).mp hs)
    rw [this]
    push_cast
    simp
  | succ m hm ih =>
    have hb : (N m (fun σ ↦ A m σ ∧ IsBest σ k) : ℝ) * m ≤ N m (A m) * (k + 1) := by
      have h := N_noCandAfter hA m hm
      have hle : N m (fun σ ↦ A m σ ∧ IsBest σ k) ≤ N m (fun σ ↦ A m σ ∧ NoCandAfter σ k) :=
        N_mono fun σ hσ ↦ ⟨hσ.1, ((isBest_iff σ k).mp hσ.2).2⟩
      exact_mod_cast (Nat.mul_le_mul_right m hle).trans h.le
    rw [N_second_succ hA hm, N_local_succ hA hm]
    have hm1 : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
    push_cast
    rw [hm1]
    have := mul_le_mul_of_nonneg_left (add_le_add ih hb) (by positivity : (0 : ℝ) ≤ m + 1)
    linarith

end Count

/-! ### Stopping rules -/

/-- Started at position `k`, the rule first stops at a position `j ≥ k` that holds the second
best item. -/
def WinsSecondFrom (S : Rule) (k : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ j, k ≤ j ∧ IsSecond σ j ∧ S j n σ ∧ ∀ i, k ≤ i → i < j → ¬ S i n σ

lemma winsSecond_of_stop {S : Rule} {k n : ℕ} {σ : Perm (Fin n)} (hs : S k n σ) :
    WinsSecondFrom S k σ ↔ IsSecond σ k := by
  constructor
  · rintro ⟨j, hkj, hj, -, hfirst⟩
    rcases eq_or_lt_of_le hkj with rfl | h
    · exact hj
    · exact absurd hs (hfirst k le_rfl h)
  · exact fun h ↦ ⟨k, le_rfl, h, hs, fun i hi hik ↦ absurd hik (not_lt.mpr hi)⟩

lemma winsSecond_of_not_stop {S : Rule} {k n : ℕ} {σ : Perm (Fin n)} (hs : ¬ S k n σ) :
    WinsSecondFrom S k σ ↔ WinsSecondFrom S (k + 1) σ := by
  constructor
  · rintro ⟨j, hkj, hj, hsj, hfirst⟩
    have : k ≠ j := fun e ↦ hs (e ▸ hsj)
    exact ⟨j, by omega, hj, hsj, fun i hi hij ↦ hfirst i (by omega) hij⟩
  · rintro ⟨j, hkj, hj, hsj, hfirst⟩
    refine ⟨j, by omega, hj, hsj, fun i hi hij ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | h
    · exact hs
    · exact hfirst i h hij

lemma winsSecond_end {S : Rule} {n k : ℕ} (hk : n ≤ k) (σ : Perm (Fin n)) :
    ¬ WinsSecondFrom S k σ := by
  rintro ⟨j, hkj, ⟨h, -⟩, -⟩
  omega

/-- Split by whether the rule stops at `k`. -/
lemma N_winsSecond_split (S : Rule) (n k : ℕ) (A : Perm (Fin n) → Prop) :
    N n (fun σ ↦ A σ ∧ WinsSecondFrom S k σ) =
      N n (fun σ ↦ (A σ ∧ S k n σ) ∧ IsSecond σ k) +
        N n (fun σ ↦ (A σ ∧ ¬ S k n σ) ∧ WinsSecondFrom S (k + 1) σ) := by
  rw [N_split _ (fun σ ↦ S k n σ)]
  congr 1
  · refine N_congr fun σ ↦ ?_
    constructor
    · rintro ⟨⟨a, w⟩, s⟩; exact ⟨⟨a, s⟩, (winsSecond_of_stop s).mp w⟩
    · rintro ⟨⟨a, s⟩, w⟩; exact ⟨⟨a, (winsSecond_of_stop s).mpr w⟩, s⟩
  · refine N_congr fun σ ↦ ?_
    constructor
    · rintro ⟨⟨a, w⟩, s⟩; exact ⟨⟨a, s⟩, (winsSecond_of_not_stop s).mp w⟩
    · rintro ⟨⟨a, s⟩, w⟩; exact ⟨⟨a, (winsSecond_of_not_stop s).mpr w⟩, s⟩

/-! ### No adapted rule does better -/

/-- `n (n - 1)` times the optimal win probability after `k` items have been rejected. -/
noncomputable def bound (n k : ℕ) : ℝ :=
  if n ≤ 2 * k then (k : ℝ) * (n - k) else ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ))

/-- `⌊n/2⌋ (n - ⌊n/2⌋)` is the largest value of `j (n - j)`. -/
lemma mul_sub_le_half (n j : ℕ) :
    (j : ℝ) * (n - j) ≤ ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) := by
  -- `(j - h)(j - (n - h)) ≥ 0`, since `h` and `n - h` are equal or consecutive.
  have key : (0 : ℤ) ≤ ((j : ℤ) - (n / 2 : ℕ)) * (j - (n - (n / 2 : ℕ))) := by
    rcases le_total (j : ℤ) (n / 2 : ℕ) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rcases eq_or_lt_of_le h with h' | h'
      · rw [h']; simp
      · exact mul_nonneg (by omega) (by omega)
  have : (0 : ℝ) ≤ ((j : ℝ) - (n / 2 : ℕ)) * (j - (n - (n / 2 : ℕ))) := by exact_mod_cast key
  linarith

lemma mul_sub_le_bound (n k : ℕ) : (k : ℝ) * (n - k) ≤ bound n k := by
  unfold bound
  split_ifs
  · exact le_rfl
  · exact mul_sub_le_half n k

lemma bound_le (n k : ℕ) : bound n k ≤ ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) := by
  unfold bound
  split_ifs
  · exact mul_sub_le_half n k
  · exact le_rfl

/-- **Backward induction over all adapted rules.** Whatever is known about the first `k`
items, a rule that has not stopped yet wins with probability at most
`bound n k / (n (n - 1))`. -/
theorem N_winsSecond_le {S : Rule} (hS : Adapted S) {n k : ℕ} (hkn : k ≤ n) :
    ∀ A : ∀ m, Perm (Fin m) → Prop, Local k A →
      (N n (fun σ ↦ A n σ ∧ WinsSecondFrom S k σ) : ℝ) * (n * (n - 1)) ≤
        N n (A n) * bound n k := by
  induction hkn using Nat.decreasingInduction with
  | self =>
    intro A _
    rw [N_congr (F := fun _ ↦ False) fun σ ↦ iff_false_intro fun h ↦
      winsSecond_end le_rfl σ h.2, N_false]
    have := mul_sub_le_bound n n
    rw [sub_self, mul_zero] at this
    simpa using mul_nonneg (Nat.cast_nonneg (N n (A n))) this
  | of_succ k hk ih =>
    intro A hA
    have hA' : Local (k + 1) A := hA.mono (Nat.le_succ k)
    -- One step from an event `B` about the first `k + 1` items: stop, or go on.
    have step : ∀ B : ∀ m, Perm (Fin m) → Prop, Local (k + 1) B → ∀ c : ℝ,
        bound n (k + 1) ≤ c →
        (N n (fun σ ↦ (B n σ ∧ S k n σ) ∧ IsSecond σ k) : ℝ) * (n * (n - 1)) ≤
          N n (fun σ ↦ B n σ ∧ S k n σ) * c →
        (N n (fun σ ↦ B n σ ∧ WinsSecondFrom S k σ) : ℝ) * (n * (n - 1)) ≤
          N n (B n) * c := by
      intro B hB c hc hstop
      have hgo := ih _ (hB.and (hS k).not)
      beta_reduce at hgo
      have hgo' := hgo.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
      have hsplit := N_split (B n) (fun σ ↦ S k n σ)
      beta_reduce at hsplit
      rw [N_winsSecond_split, hsplit]
      push_cast
      linarith
    -- The two kinds of item at position `k`.
    have hE := hA'.and (local_isRel2 k)
    have hF := hA'.and (local_isRel2 k).not
    have hstopE := N_second_of_rel2 (hE.and (hS k)) (fun _ _ h ↦ h.1.2) n hk
    have hstopF := N_second_le (hF.and (hS k)) (fun _ _ h ↦ h.1.2) n hk
    beta_reduce at hstopE hstopF
    have hkn : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    have hb0 : ((k : ℝ) + 1) * (n - (k + 1)) ≤ bound n (k + 1) := by
      have := mul_sub_le_bound n (k + 1); push_cast at this; exact this
    have hFle := step _ hF (bound n (k + 1)) le_rfl
      (hstopF.trans (mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _)))
    have hsplitW := N_split (fun σ ↦ A n σ ∧ WinsSecondFrom S k σ) (fun σ ↦ IsRel2 σ k)
    have hsplitA := N_split (A n) (fun σ ↦ IsRel2 σ k)
    beta_reduce at hsplitW hsplitA hFle
    rw [N_congr fun σ ↦ and_right_comm, N_congr (E := fun σ ↦ (A n σ ∧ _) ∧ ¬ IsRel2 σ k)
      fun σ ↦ and_right_comm] at hsplitW
    rw [hsplitW]
    by_cases h2k : n ≤ 2 * k
    · -- Late: stopping at a second best item is worth it.
      have hk1 : 1 ≤ k := by omega
      have h2kR : (n : ℝ) ≤ 2 * k := by exact_mod_cast h2k
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hb : bound n (k + 1) = ((k : ℝ) + 1) * (n - (k + 1)) := by
        rw [bound, ite_eq_left (by omega)]; push_cast; ring
      have hEle := step _ hE (((k : ℝ) + 1) * k)
        (by rw [hb]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hstopE.le
      beta_reduce at hEle
      have hcount : (N n (fun σ ↦ A n σ ∧ IsRel2 σ k) : ℝ) * (k + 1) = N n (A n) := by
        exact_mod_cast N_rel2 hk1 hA n hk
      have hsum : (N n (A n) : ℝ) = N n (fun σ ↦ A n σ ∧ IsRel2 σ k) +
          N n (fun σ ↦ A n σ ∧ ¬ IsRel2 σ k) := by exact_mod_cast hsplitA
      rw [bound, ite_eq_left h2k]
      rw [hb] at hFle
      push_cast
      have hF' : (N n (fun σ ↦ A n σ ∧ ¬ IsRel2 σ k) : ℝ) =
          N n (fun σ ↦ A n σ ∧ IsRel2 σ k) * k := by linarith
      rw [hF'] at hFle
      rw [← hcount]
      linarith
    · -- Early: every choice is worth at most `⌊n/2⌋ (n - ⌊n/2⌋)`.
      have hb1 : ((k : ℝ) + 1) * k ≤ ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) := by
        have h1 := mul_sub_le_half n k
        have h2 : (2 : ℝ) * k + 1 ≤ n := by exact_mod_cast (show 2 * k + 1 ≤ n by omega)
        have h3 : (k : ℝ) * (k + 1) ≤ k * (n - k) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
        linarith
      have hEle := step _ hE _ (bound_le n (k + 1))
        (hstopE.le.trans (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)))
      beta_reduce at hEle
      have hFle' := hFle.trans (mul_le_mul_of_nonneg_left (bound_le n (k + 1))
        (Nat.cast_nonneg _))
      rw [bound, ite_eq_right h2k, hsplitA]
      push_cast
      linarith

/-! ### The threshold rule reaches the bound -/

/-- Reject the first `s` items, then take the first item that is second best so far. -/
def postdocRule (s : ℕ) : Rule := fun k _ σ ↦ s ≤ k ∧ IsRel2 σ k

lemma adapted_postdocRule (s : ℕ) : Adapted (postdocRule s) := fun k m hm σ ↦ by
  change s ≤ k ∧ IsRel2 σ k ↔ s ≤ k ∧ IsRel2 (res σ) k
  rw [isRel2_iff_res σ (by omega)]

lemma N_postdocRule {s n k : ℕ} (hs : 1 ≤ s) (hkn : k ≤ n) (hsk : s ≤ k) :
    ∀ A : ∀ m, Perm (Fin m) → Prop, Local k A →
      (N n (fun σ ↦ A n σ ∧ WinsSecondFrom (postdocRule s) k σ) : ℝ) * (n * (n - 1)) =
        N n (A n) * (k * (n - k)) := by
  induction hkn using Nat.decreasingInduction with
  | self =>
    intro A _
    rw [N_congr (F := fun _ ↦ False) fun σ ↦ iff_false_intro fun h ↦
      winsSecond_end le_rfl σ h.2, N_false]
    simp
  | of_succ k hk ih =>
    intro A hA
    have hA' : Local (k + 1) A := hA.mono (Nat.le_succ k)
    have hr : ∀ σ : Perm (Fin n), postdocRule s k n σ ↔ IsRel2 σ k := fun σ ↦ and_iff_right hsk
    have hstop := N_second_of_rel2 (hA'.and (local_isRel2 k)) (fun _ _ h ↦ h.2) n hk
    have hgo := ih (by omega) _ (hA'.and (local_isRel2 k).not)
    beta_reduce at hstop hgo
    have hcount : (N n (fun σ ↦ A n σ ∧ IsRel2 σ k) : ℝ) * (k + 1) = N n (A n) := by
      exact_mod_cast N_rel2 (by omega) hA n hk
    have hsplitA := N_split (A n) (fun σ ↦ IsRel2 σ k)
    beta_reduce at hsplitA
    have hsum : (N n (A n) : ℝ) = N n (fun σ ↦ A n σ ∧ IsRel2 σ k) +
        N n (fun σ ↦ A n σ ∧ ¬ IsRel2 σ k) := by exact_mod_cast hsplitA
    have hF' : (N n (fun σ ↦ A n σ ∧ ¬ IsRel2 σ k) : ℝ) =
        N n (fun σ ↦ A n σ ∧ IsRel2 σ k) * k := by linarith
    rw [N_winsSecond_split]
    simp only [hr]
    push_cast at hgo ⊢
    rw [add_mul, hstop, hgo, hF', ← hcount]
    ring

/-- **The win probability of a threshold rule.** Rejecting the first `s ≥ 1` items and then
taking the first one that is second best so far picks the second best item with probability
`s (n - s) / (n (n - 1))`. -/
theorem prob_postdocRule {n s : ℕ} (hn : 2 ≤ n) (hs : 1 ≤ s) (hsn : s ≤ n) :
    prob n (fun σ ↦ WinsSecondFrom (postdocRule s) 0 σ) =
      (s : ℝ) * (n - s) / (n * (n - 1)) := by
  have hstart : ∀ σ : Perm (Fin n), WinsSecondFrom (postdocRule s) 0 σ ↔
      True ∧ WinsSecondFrom (postdocRule s) s σ := fun σ ↦ by
    rw [true_and]
    constructor
    · rintro ⟨j, -, hj, hsj, hfirst⟩
      exact ⟨j, hsj.1, hj, hsj, fun i _ hij ↦ hfirst i (Nat.zero_le i) hij⟩
    · rintro ⟨j, hsj', hj, hsj, hfirst⟩
      refine ⟨j, Nat.zero_le j, hj, hsj, fun i _ hij h ↦ hfirst i h.1 hij h⟩
  have h := N_postdocRule hs hsn le_rfl (fun _ _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  beta_reduce at h
  rw [N_true] at h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith) (by linarith)
  unfold prob
  rw [N_congr hstart, div_eq_div_iff (by positivity) hd.ne', h]
  ring

/-- **The postdoc problem.** Rejecting the first `⌊n/2⌋` items and then taking the first one
that is second best so far picks the second best item with probability
`⌊n/2⌋ (n - ⌊n/2⌋) / (n (n - 1))`, and no rule that decides from the relative ranks seen so far
does better. -/
theorem postdoc_optimal {n : ℕ} (hn : 2 ≤ n) :
    prob n (fun σ ↦ WinsSecondFrom (postdocRule (n / 2)) 0 σ) =
        ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) / (n * (n - 1)) ∧
      ∀ S : Rule, Adapted S → prob n (fun σ ↦ WinsSecondFrom S 0 σ) ≤
        prob n (fun σ ↦ WinsSecondFrom (postdocRule (n / 2)) 0 σ) := by
  have heq := prob_postdocRule hn (show 1 ≤ n / 2 by omega) (Nat.div_le_self n 2)
  refine ⟨heq, fun S hS ↦ ?_⟩
  have h := N_winsSecond_le hS (Nat.zero_le n) (fun _ _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  beta_reduce at h
  rw [N_congr fun σ ↦ iff_of_eq (true_and _), N_true] at h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (0 : ℝ) < n * (n - 1) := mul_pos (by linarith) (by linarith)
  have h' := h.trans (mul_le_mul_of_nonneg_left (bound_le n 0) (Nat.cast_nonneg _))
  rw [heq]
  unfold prob
  rw [div_le_div_iff₀ (by positivity) hd]
  linarith

/-! ### The limit `1/4` -/

/-- The optimal win probability is `1/4 + 1/(4(n - 1))` for even `n` and `1/4 + 1/(4n)` for
odd `n`, so it lies between `1/4` and `1/4 + 1/(4(n - 1))`. -/
lemma postdoc_bounds {n : ℕ} (hn : 2 ≤ n) :
    1 / 4 ≤ ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) / (n * (n - 1)) ∧
      ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) / (n * (n - 1)) ≤
        1 / 4 + 1 / 4 * (1 / ((n : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h0 : (0 : ℝ) < n := by linarith
  have hd : (0 : ℝ) < n * (n - 1) := mul_pos h0 h1
  have e : (1 : ℝ) / 4 + 1 / 4 * (1 / ((n : ℝ) - 1)) = n ^ 2 / 4 / (n * (n - 1)) := by
    field_simp; ring
  -- `4 h (n - h) = n² - (n - 2h)²` with `n - 2h ∈ {0, 1}`.
  have ha : (0 : ℝ) ≤ n - 2 * (n / 2 : ℕ) := by
    have : ((2 * (n / 2) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    push_cast at this; linarith
  have hb : (n : ℝ) - 2 * (n / 2 : ℕ) ≤ 1 := by
    have : (n : ℝ) ≤ ((2 * (n / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this; linarith
  constructor
  · rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
  · rw [e, div_le_div_iff_of_pos_right hd]
    nlinarith [sq_nonneg ((n : ℝ) - 2 * (n / 2 : ℕ))]

/-- **The limit.** The optimal probability of picking the second best item tends to `1/4`. -/
theorem tendsto_postdoc :
    Tendsto (fun n : ℕ ↦ prob n (fun σ ↦ WinsSecondFrom (postdocRule (n / 2)) 0 σ)) atTop
      (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right atTop (-1 : ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 4 + 1 / 4 * (1 / ((n : ℝ) - 1))) atTop
      (𝓝 (1 / 4)) := by
    have := (h1.const_mul (1 / 4)).const_add (1 / 4)
    rwa [mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [(postdoc_optimal hn).1]; exact (postdoc_bounds hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [(postdoc_optimal hn).1]; exact (postdoc_bounds hn).2

/-- For large `n` the second best item is harder to pick than the best one: `1/4 < 1/e`. -/
lemma quarter_lt_inv_e : (1 : ℝ) / 4 < (Real.exp 1)⁻¹ := by
  rw [one_div]
  exact inv_strictAnti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

end Secretary
