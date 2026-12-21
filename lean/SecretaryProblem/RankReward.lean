/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Postdoc

/-!
# Optimal stopping for any reward that depends on the final rank

Picking the best item, the second best item or one of the best three items are all the same
problem: we stop at one item and get a reward `q r`, where `r` is its rank among all `n` items
(`0` is the best). This file solves it for *every* `q : ℕ → ℝ`, over all adapted rules, that
is, rules that see the relative order of all the items so far.

* `pay q d m r`: the expected reward of an item that has rank `r` among the first `m` items,
  when `d` more items are to come;
* `val q d k`: the optimal expected reward when `k` items have been rejected and `d` are left,
  by backward induction. The relative rank of the next item is uniform on `0, …, k`, and we
  take the better of stopping (`pay`) and going on (`val`);
* `optRule q n`: stop when `pay` is at least `val`;
* `rank_optimal`: `optRule q n` earns exactly `val q n 0`, and no adapted rule earns more;
* `E_reward_eq_val`: so does every rule that makes the better choice at each step, whatever it
  does in ties. This is how to check that an explicit rule is optimal;
* `val_reverse`: turning the ranking upside down does not change the optimal value.

A rule that never stops earns `0`. No assumption on `q` is needed.

Two facts carry the proof. The relative rank of the next item is independent of everything
seen before (`E_local_mul_relRank`), and the expected reward of an item depends on the past
only through its relative rank (`E_local_mul_rk`).

The problems of `Stopping.lean` and `Postdoc.lean` are the cases where `q` is `1` at rank `0`
or at rank `1` and `0` elsewhere (`E_reward_best`, `E_reward_second`), so their optimal values
satisfy the same recursion (`val_best`, `val_second`).
-/

open Finset Equiv
open scoped Nat

namespace Secretary

/-! ### Averages over rankings -/

/-- The average of `F` over all rankings of `n` items. -/
noncomputable def E (n : ℕ) (F : Perm (Fin n) → ℝ) : ℝ := (∑ σ, F σ) / (n ! : ℝ)

lemma E_mono {n : ℕ} {F G : Perm (Fin n) → ℝ} (h : ∀ σ, F σ ≤ G σ) : E n F ≤ E n G :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ ↦ h σ) (by positivity)

lemma E_congr {n : ℕ} {F G : Perm (Fin n) → ℝ} (h : ∀ σ, F σ = G σ) : E n F = E n G := by
  rw [funext h]

lemma E_add {n : ℕ} (F G : Perm (Fin n) → ℝ) :
    E n (fun σ ↦ F σ + G σ) = E n F + E n G := by
  unfold E; rw [sum_add_distrib, add_div]

lemma E_mul_const {n : ℕ} (F : Perm (Fin n) → ℝ) (c : ℝ) :
    E n (fun σ ↦ F σ * c) = E n F * c := by
  unfold E; rw [← sum_mul, div_mul_eq_mul_div]

lemma E_one (n : ℕ) : E n (fun _ ↦ 1) = 1 := by
  unfold E
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_self (by positivity)]

open Classical in
/-- The average of an indicator is the probability of the event. -/
lemma E_ite {n : ℕ} (A : Perm (Fin n) → Prop) :
    E n (fun σ ↦ if A σ then 1 else 0) = prob n A := by
  unfold E prob N
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Averaging over the rank `v` of the last item and the order `π` of the others. -/
lemma E_succ {m : ℕ} (F : Fin (m + 1) → Perm (Fin m) → ℝ) :
    E (m + 1) (fun σ ↦ F (σ (Fin.last m)) (res σ)) =
      E m (fun π ↦ (∑ v, F v π) / (m + 1)) := by
  unfold E
  have h : ∑ σ : Perm (Fin (m + 1)), F (σ (Fin.last m)) (res σ) = ∑ π, ∑ v, F v π := by
    rw [← peel.sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun π _ ↦ sum_congr rfl fun v _ ↦ ?_
    rw [← peel_symm_fst, res, Equiv.symm_apply_apply]
  rw [h, ← sum_div, Nat.factorial_succ, div_div]
  push_cast
  rfl

/-! ### Ranks and relative ranks -/

/-- The final rank of the item at position `k` (`0` is the best). -/
def rk {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : ℕ := if h : k < n then σ ⟨k, h⟩ else 0

/-- The relative rank of the item at position `k`: how many earlier items are better. -/
def relRank {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : ℕ :=
  if h : k < n then #{j : Fin n | (j : ℕ) < k ∧ σ j < σ ⟨k, h⟩} else 0

section Peel

variable {m : ℕ}

lemma rk_last (σ : Perm (Fin (m + 1))) : rk σ m = σ (Fin.last m) := by
  unfold rk; rw [dite_eq_left (by omega)]; rfl

lemma rk_lt (σ : Perm (Fin m)) {k : ℕ} (hk : k < m) : rk σ k < m := by
  unfold rk; rw [dite_eq_left hk]; exact Fin.isLt _

/-- A new last item pushes an earlier item down by one rank exactly when it is better. -/
lemma rk_succ (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    rk σ k = if rk (res σ) k < σ (Fin.last m) then rk (res σ) k else rk (res σ) k + 1 := by
  have h := apply_castSucc σ ⟨k, hk⟩
  unfold rk
  rw [dite_eq_left (show k < m + 1 by omega), dite_eq_left hk,
    show (⟨k, by omega⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).castSucc from rfl, h, Fin.succAbove]
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

lemma relRank_res (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    relRank σ k = relRank (res σ) k := by
  unfold relRank
  rw [dite_eq_left (show k < m + 1 by omega), dite_eq_left hk]
  symm
  refine card_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h) fun j hj ↦ ?_
  · simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have := (not_congr (res_le_iff σ ⟨k, hk⟩ j)).mpr (not_le.mpr hj.2)
    exact not_le.mp this
  · simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨⟨j, by omega⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hj.1, not_le.mp ?_⟩
    exact (not_congr (res_le_iff σ ⟨k, hk⟩ ⟨j, by omega⟩)).mp (not_le.mpr hj.2)

lemma relRank_le (σ : Perm (Fin m)) (k : ℕ) : relRank σ k ≤ k := by
  unfold relRank
  split_ifs with h
  · refine (card_le_card_of_injOn (t := range k) (fun j : Fin m ↦ (j : ℕ)) (fun j hj ↦ ?_)
      fun _ _ _ _ h ↦ Fin.ext h).trans (card_range k).le
    exact mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hj)).2.1)
  · exact Nat.zero_le k

lemma relRank_last (σ : Perm (Fin (m + 1))) : relRank σ m = σ (Fin.last m) := by
  unfold relRank
  rw [dite_eq_left (by omega)]
  have h : #{j : Fin (m + 1) | (j : ℕ) < m ∧ σ j < σ ⟨m, by omega⟩} =
      #(Finset.Iio (σ (Fin.last m))) := by
    refine card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
      fun x hx ↦ ⟨σ.symm x, ?_, by simp⟩
    · simp only [mem_filter, mem_univ, true_and] at hj
      exact mem_Iio.mpr hj.2
    · rw [mem_Iio] at hx
      simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply]
      refine ⟨?_, hx⟩
      have hne : σ.symm x ≠ Fin.last m := fun e ↦ by
        rw [← e, Equiv.apply_symm_apply] at hx; exact lt_irrefl _ hx
      have := Fin.val_ne_of_ne hne
      rw [Fin.val_last] at this
      omega
  rw [h, Fin.card_Iio]

end Peel

/-! ### Quantities that depend on the first items only -/

/-- A quantity that depends only on the relative order of the first `a` items. -/
def LocalF (a : ℕ) (g : ∀ n, Perm (Fin n) → ℝ) : Prop :=
  ∀ m, a ≤ m → ∀ σ : Perm (Fin (m + 1)), g (m + 1) σ = g m (res σ)

lemma LocalF.mono {a b : ℕ} {g : ∀ n, Perm (Fin n) → ℝ} (h : LocalF a g) (hab : a ≤ b) :
    LocalF b g := fun m hm σ ↦ h m (hab.trans hm) σ

lemma LocalF.mul {a : ℕ} {g h : ∀ n, Perm (Fin n) → ℝ} (hg : LocalF a g) (hh : LocalF a h) :
    LocalF a (fun n σ ↦ g n σ * h n σ) := fun m hm σ ↦ by
  change g (m + 1) σ * h (m + 1) σ = g m (res σ) * h m (res σ)
  rw [hg m hm σ, hh m hm σ]

open Classical in
lemma Local.localF {a : ℕ} {A : ∀ n, Perm (Fin n) → Prop} (hA : Local a A) (x y : ℝ) :
    LocalF a (fun n σ ↦ if A n σ then x else y) := fun m hm σ ↦ by
  change (if A (m + 1) σ then x else y) = if A m (res σ) then x else y
  simp only [hA m hm σ]

lemma localF_relRank (k : ℕ) (f : ℕ → ℝ) : LocalF (k + 1) (fun _ σ ↦ f (relRank σ k)) :=
  fun m hm σ ↦ by
    change f (relRank σ k) = f (relRank (res σ) k)
    rw [relRank_res σ (by omega)]

/-- Its average does not depend on how many items follow. -/
lemma E_local {a : ℕ} {g : ∀ n, Perm (Fin n) → ℝ} (hg : LocalF a g) {n : ℕ} (hn : a ≤ n) :
    E n (g n) = E a (g a) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, E_congr (hg m hm), E_succ fun _ π ↦ g m π]
    refine E_congr fun π ↦ ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp

/-- **The next relative rank is uniform and independent of the past.** -/
theorem E_local_mul_relRank {k n : ℕ} (hk : k < n) {g : ∀ n, Perm (Fin n) → ℝ}
    (hg : LocalF k g) (f : ℕ → ℝ) :
    E n (fun σ ↦ g n σ * f (relRank σ k)) =
      E n (g n) * ((∑ r ∈ range (k + 1), f r) / (k + 1)) := by
  rw [E_local ((hg.mono (Nat.le_succ k)).mul (localF_relRank k f)) hk, E_local hg hk.le,
    ← E_mul_const]
  have h : ∀ σ : Perm (Fin (k + 1)), g (k + 1) σ * f (relRank σ k) =
      g k (res σ) * f (σ (Fin.last k) : ℕ) := fun σ ↦ by
    rw [hg k le_rfl σ, relRank_last]
  rw [E_congr h, E_succ fun v π ↦ g k π * f (v : ℕ)]
  refine E_congr fun π ↦ ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range f (k + 1), mul_div_assoc]

/-! ### The expected reward of an item -/

/-- The expected reward `q` of an item that has rank `r` among the first `m` items, when `d`
more items are to come. The next item is better than it with probability `(r + 1)/(m + 1)`. -/
noncomputable def pay (q : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, r => q r
  | d + 1, m, r =>
    ((r + 1) * pay q d (m + 1) (r + 1) + ((m : ℝ) - r) * pay q d (m + 1) r) / (m + 1)

lemma sum_fin_push {m r : ℕ} (hr : r < m) (x y : ℝ) :
    ∑ v : Fin (m + 1), (if r < (v : ℕ) then x else y) = (r + 1) * y + ((m : ℝ) - r) * x := by
  rw [Fin.sum_univ_eq_sum_range (fun v ↦ if r < v then x else y) (m + 1),
    ← sum_range_add_sum_Ico _ (show r + 1 ≤ m + 1 by omega),
    sum_congr rfl fun v hv ↦ ite_eq_right (by have := mem_range.mp hv; omega),
    sum_congr (s₁ := Ico (r + 1) (m + 1)) rfl fun v hv ↦
      ite_eq_left (by have := (mem_Ico.mp hv).1; omega),
    sum_const, sum_const, card_range, Nat.card_Ico, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_sub (by omega)]
  push_cast
  ring

lemma E_mul_rk (q : ℕ → ℝ) {k : ℕ} {g : ∀ n, Perm (Fin n) → ℝ} (hg : LocalF (k + 1) g) :
    ∀ d m, k < m → E (m + d) (fun σ ↦ g (m + d) σ * q (rk σ k)) =
      E m (fun σ ↦ g m σ * pay q d m (rk σ k)) := by
  suffices h : ∀ d m n, k < m → n = m + d → E n (fun σ ↦ g n σ * q (rk σ k)) =
      E m (fun σ ↦ g m σ * pay q d m (rk σ k)) from fun d m hm ↦ h d m _ hm rfl
  intro d
  induction d with
  | zero => rintro m n - rfl; rfl
  | succ d ih =>
    intro m n hm hn
    rw [ih (m + 1) n (by omega) (by omega)]
    have h : ∀ σ : Perm (Fin (m + 1)), g (m + 1) σ * pay q d (m + 1) (rk σ k) =
        g m (res σ) * (if rk (res σ) k < (σ (Fin.last m) : ℕ)
          then pay q d (m + 1) (rk (res σ) k) else pay q d (m + 1) (rk (res σ) k + 1)) :=
      fun σ ↦ by rw [hg m hm σ, rk_succ σ hm]; split_ifs <;> rfl
    rw [E_congr h, E_succ fun v π ↦ g m π * (if rk π k < (v : ℕ)
      then pay q d (m + 1) (rk π k) else pay q d (m + 1) (rk π k + 1))]
    refine E_congr fun π ↦ ?_
    rw [← mul_sum, sum_fin_push (rk_lt π hm), mul_div_assoc, pay]

/-- **The reward depends on the past only through the relative rank.** -/
theorem E_local_mul_rk (q : ℕ → ℝ) {k d n : ℕ} (hn : n = k + 1 + d)
    {g : ∀ n, Perm (Fin n) → ℝ} (hg : LocalF (k + 1) g) :
    E n (fun σ ↦ g n σ * q (rk σ k)) =
      E n (fun σ ↦ g n σ * pay q d (k + 1) (relRank σ k)) := by
  subst hn
  rw [E_mul_rk q hg d (k + 1) (Nat.lt_succ_self k),
    E_local (hg.mul (localF_relRank k (pay q d (k + 1)))) (Nat.le_add_right _ _)]
  exact E_congr fun σ ↦ by rw [rk_last, relRank_last]

/-! ### Rules and their rewards -/

open Classical in
/-- What the rule `S` earns on `σ` if it starts at position `k` and may look at `d` items:
the reward of the first item it stops at, or `0` if it never stops. -/
noncomputable def reward (q : ℕ → ℝ) (S : Rule) {n : ℕ} (σ : Perm (Fin n)) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d + 1, k => if S k n σ then q (rk σ k) else reward q S σ d (k + 1)

/-- The optimal expected reward when `k` items have been rejected and `d` are left. -/
noncomputable def val (q : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d + 1, k =>
    (∑ r ∈ range (k + 1), max (pay q d (k + 1) r) (val q d (k + 1))) / (k + 1)

/-- The optimal rule for `n` items: stop when the expected reward of the current item is at
least the value of going on. -/
def optRule (q : ℕ → ℝ) (n : ℕ) : Rule := fun k _ σ ↦
  val q (n - (k + 1)) (k + 1) ≤ pay q (n - (k + 1)) (k + 1) (relRank σ k)

lemma adapted_optRule (q : ℕ → ℝ) (n : ℕ) : Adapted (optRule q n) := fun k m hm σ ↦ by
  unfold optRule
  rw [relRank_res σ (by omega)]

section Induction

variable {q : ℕ → ℝ} {S : Rule} {n : ℕ}

open Classical in
/-- One step: the reward splits into stopping now, worth `pay`, and going on. -/
lemma E_reward_succ (hS : Adapted S) {d k : ℕ} (hn : n = k + 1 + d)
    {g : ∀ n, Perm (Fin n) → ℝ} (hg : LocalF k g) :
    E n (fun σ ↦ g n σ * reward q S σ (d + 1) k) =
      E n (fun σ ↦ g n σ * (if S k n σ then 1 else 0) * pay q d (k + 1) (relRank σ k)) +
        E n (fun σ ↦ g n σ * (if S k n σ then 0 else 1) * reward q S σ d (k + 1)) := by
  rw [← E_local_mul_rk q hn ((hg.mono (Nat.le_succ k)).mul ((hS k).localF 1 0)), ← E_add]
  refine E_congr fun σ ↦ ?_
  rw [reward]
  split_ifs <;> ring

/-- **Backward induction, upper bound.** Whatever has been seen of the first `k` items (a
weight `g ≥ 0` that depends on their relative order), no adapted rule earns more than `val`
from there. -/
theorem E_reward_le (hS : Adapted S) :
    ∀ d k, n = k + d → ∀ g : ∀ n, Perm (Fin n) → ℝ, LocalF k g → (∀ n σ, 0 ≤ g n σ) →
      E n (fun σ ↦ g n σ * reward q S σ d k) ≤ E n (g n) * val q d k := by
  classical
  intro d
  induction d with
  | zero =>
    intro k _ g _ _
    simp [reward, val, E]
  | succ d ih =>
    intro k hn g hg hg0
    have hg' := (hg.mono (Nat.le_succ k)).mul ((hS k).localF 0 1)
    have hgo := ih (k + 1) (by omega) _ hg'
      (fun m σ ↦ mul_nonneg (hg0 m σ) (by split_ifs <;> norm_num))
    beta_reduce at hgo
    rw [E_reward_succ hS (by omega) hg, val,
      ← E_local_mul_relRank (show k < n by omega) hg
        fun r ↦ max (pay q d (k + 1) r) (val q d (k + 1))]
    refine (add_le_add_right hgo _).trans ?_
    rw [← E_mul_const, ← E_add]
    refine E_mono fun σ ↦ ?_
    split_ifs
    · simpa using mul_le_mul_of_nonneg_left
        (le_max_left (pay q d (k + 1) (relRank σ k)) (val q d (k + 1))) (hg0 n σ)
    · simpa using mul_le_mul_of_nonneg_left
        (le_max_right (pay q d (k + 1) (relRank σ k)) (val q d (k + 1))) (hg0 n σ)

/-- **Backward induction, equality.** A rule that stops only when stopping is at least as good
as going on, and goes on only when that is at least as good as stopping, earns exactly `val`.
In a tie it may do either. -/
theorem E_reward_eq (hS : Adapted S)
    (hopt : ∀ k d, n = k + 1 + d → ∀ σ : Perm (Fin n),
      (S k n σ → val q d (k + 1) ≤ pay q d (k + 1) (relRank σ k)) ∧
        (¬ S k n σ → pay q d (k + 1) (relRank σ k) ≤ val q d (k + 1))) :
    ∀ d k, n = k + d → ∀ g : ∀ n, Perm (Fin n) → ℝ, LocalF k g →
      E n (fun σ ↦ g n σ * reward q S σ d k) = E n (g n) * val q d k := by
  classical
  intro d
  induction d with
  | zero =>
    intro k _ g _
    simp [reward, val, E]
  | succ d ih =>
    intro k hn g hg
    have hgo := ih (k + 1) (by omega) _ ((hg.mono (Nat.le_succ k)).mul ((hS k).localF 0 1))
    beta_reduce at hgo
    rw [E_reward_succ hS (by omega) hg, val,
      ← E_local_mul_relRank (show k < n by omega) hg
        fun r ↦ max (pay q d (k + 1) r) (val q d (k + 1)), hgo, ← E_mul_const, ← E_add]
    refine E_congr fun σ ↦ ?_
    obtain ⟨h1, h2⟩ := hopt k d (by omega) σ
    by_cases h : S k n σ
    · rw [ite_eq_left h, ite_eq_left h, max_eq_left (h1 h)]; ring
    · rw [ite_eq_right h, ite_eq_right h, max_eq_right (h2 h)]; ring

/-- Such a rule is optimal: it earns `val q n 0`, which by `rank_optimal` no rule beats. -/
theorem E_reward_eq_val (hS : Adapted S)
    (hopt : ∀ k d, n = k + 1 + d → ∀ σ : Perm (Fin n),
      (S k n σ → val q d (k + 1) ≤ pay q d (k + 1) (relRank σ k)) ∧
        (¬ S k n σ → pay q d (k + 1) (relRank σ k) ≤ val q d (k + 1))) :
    E n (fun σ ↦ reward q S σ n 0) = val q n 0 := by
  have h := E_reward_eq hS hopt n 0 (Nat.zero_add n).symm (fun _ _ ↦ 1) (fun _ _ _ ↦ rfl)
  simpa only [one_mul, E_one] using h

end Induction

/-- **Optimal stopping for any rank reward.** For every reward function `q` of the final rank,
the rule `optRule q n` earns `val q n 0` on average, and no rule that decides from the relative
ranks seen so far earns more. -/
theorem rank_optimal (q : ℕ → ℝ) (n : ℕ) :
    E n (fun σ ↦ reward q (optRule q n) σ n 0) = val q n 0 ∧
      ∀ S : Rule, Adapted S → E n (fun σ ↦ reward q S σ n 0) ≤ val q n 0 := by
  constructor
  · refine E_reward_eq_val (adapted_optRule q n) fun k d hd σ ↦ ?_
    unfold optRule
    rw [show n - (k + 1) = d by omega]
    exact ⟨id, fun h ↦ (not_le.mp h).le⟩
  · intro S hS
    have h := E_reward_le (q := q) hS n 0 (Nat.zero_add n).symm (fun _ _ ↦ 1)
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ zero_le_one)
    simpa only [one_mul, E_one] using h

/-! ### General facts about the optimal value -/

lemma val_nonneg (q : ℕ → ℝ) : ∀ d k, 0 ≤ val q d k := by
  intro d
  induction d with
  | zero => intro k; exact le_rfl
  | succ d ih =>
    intro k
    rw [val]
    exact div_nonneg (sum_nonneg fun r _ ↦ (ih (k + 1)).trans (le_max_right _ _))
      (by positivity)

/-- Rejecting an item never raises the optimal value. -/
lemma val_succ_le (q : ℕ → ℝ) (d k : ℕ) : val q d (k + 1) ≤ val q (d + 1) k := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [val, le_div_iff₀ hk]
  calc val q d (k + 1) * (k + 1) = ∑ _r ∈ range (k + 1), val q d (k + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := sum_le_sum fun r _ ↦ le_max_right _ _

lemma pay_reverse (q : ℕ → ℝ) {n : ℕ} : ∀ d m r, m + d = n → r < m →
    pay (fun r ↦ q (n - 1 - r)) d m r = pay q d m (m - 1 - r) := by
  intro d
  induction d with
  | zero => rintro m r rfl _; rfl
  | succ d ih =>
    intro m r hm hr
    rw [pay, pay, ih (m + 1) (r + 1) (by omega) (by omega), ih (m + 1) r (by omega) (by omega),
      show m + 1 - 1 - (r + 1) = m - 1 - r by omega, show m + 1 - 1 - r = m - 1 - r + 1 by omega]
    have hc : ((m - 1 - r : ℕ) : ℝ) = m - 1 - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hc]
    ring

lemma val_reverse_aux (q : ℕ → ℝ) {n : ℕ} : ∀ d k, k + d = n →
    val (fun r ↦ q (n - 1 - r)) d k = val q d k := by
  intro d
  induction d with
  | zero => intro k _; rfl
  | succ d ih =>
    intro k hk
    rw [val, val, ih (k + 1) (by omega),
      ← sum_range_reflect (fun r ↦ max (pay q d (k + 1) r) (val q d (k + 1)))]
    congr 1
    refine sum_congr rfl fun r hr ↦ ?_
    rw [pay_reverse q d (k + 1) r (by omega) (mem_range.mp hr)]

/-- **Symmetry.** Turning the ranking upside down does not change the optimal value. So the
`k`-th worst item is exactly as hard to pick as the `k`-th best. -/
theorem val_reverse (q : ℕ → ℝ) (n : ℕ) :
    val (fun r ↦ q (n - 1 - r)) n 0 = val q n 0 :=
  val_reverse_aux q n 0 (Nat.zero_add n)

/-! ### The best item and the second best item as special cases -/

open Classical in
/-- If `q` is `1` at rank `r₀` and `0` elsewhere, the reward is the indicator of stopping at the
item of rank `r₀`. -/
lemma reward_indicator (r₀ : ℕ) (S : Rule) {n : ℕ} (σ : Perm (Fin n)) :
    ∀ d k, k + d = n → reward (fun r ↦ if r = r₀ then 1 else 0) S σ d k =
      if ∃ j, k ≤ j ∧ (∃ h : j < n, (σ ⟨j, h⟩ : ℕ) = r₀) ∧ S j n σ ∧
        ∀ i, k ≤ i → i < j → ¬ S i n σ then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro k hk
    rw [reward, ite_eq_right]
    rintro ⟨j, hj, ⟨h, -⟩, -⟩
    omega
  | succ d ih =>
    intro k hk
    have hkn : k < n := by omega
    have hrk : rk σ k = σ ⟨k, hkn⟩ := by unfold rk; rw [dite_eq_left hkn]
    rw [reward]
    by_cases hs : S k n σ
    · rw [ite_eq_left hs]
      refine if_congr ⟨fun hr ↦ ⟨k, le_rfl, ⟨hkn, hrk ▸ hr⟩, hs, fun i hi hik ↦ by omega⟩, ?_⟩
        rfl rfl
      rintro ⟨j, hj, ⟨hjn, hr⟩, -, hfirst⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hrk.trans hr
      · exact absurd hs (hfirst k le_rfl hlt)
    · rw [ite_eq_right hs, ih (k + 1) (by omega)]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨j, hj, hr, hsj, hfirst⟩
        refine ⟨j, by omega, hr, hsj, fun i hi hij ↦ ?_⟩
        rcases eq_or_lt_of_le hi with rfl | hlt
        · exact hs
        · exact hfirst i hlt hij
      · rintro ⟨j, hj, hr, hsj, hfirst⟩
        have : k ≠ j := fun e ↦ hs (e ▸ hsj)
        exact ⟨j, by omega, hr, hsj, fun i hi hij ↦ hfirst i (by omega) hij⟩

/-- Rewarding rank `0` gives the secretary problem. -/
theorem E_reward_best (S : Rule) (n : ℕ) :
    E n (fun σ ↦ reward (fun r ↦ if r = 0 then 1 else 0) S σ n 0) =
      prob n (fun σ ↦ WinsFrom S 0 σ) := by
  classical
  rw [← E_ite]
  exact E_congr fun σ ↦ reward_indicator 0 S σ n 0 (Nat.zero_add n)

/-- Rewarding rank `1` gives the postdoc problem. -/
theorem E_reward_second (S : Rule) (n : ℕ) :
    E n (fun σ ↦ reward (fun r ↦ if r = 1 then 1 else 0) S σ n 0) =
      prob n (fun σ ↦ WinsSecondFrom S 0 σ) := by
  classical
  rw [← E_ite]
  exact E_congr fun σ ↦ reward_indicator 1 S σ n 0 (Nat.zero_add n)

/-- For the best item, the recursion gives the value `v(1)` of Theorem 3.1. -/
theorem val_best {n : ℕ} (hn : 1 ≤ n) : val (fun r ↦ if r = 0 then 1 else 0) n 0 = v n 1 := by
  obtain ⟨h1, h2⟩ := rank_optimal (fun r ↦ if r = 0 then 1 else 0) n
  apply le_antisymm
  · rw [← h1, E_reward_best]
    exact prob_wins_le (adapted_optRule _ n) hn
  · rw [← (threshold_optimal hn).1, ← E_reward_best]
    exact h2 _ (adapted_thresholdRule _)

/-- For the second best item, it gives the value of `postdoc_optimal`. -/
theorem val_second {n : ℕ} (hn : 2 ≤ n) : val (fun r ↦ if r = 1 then 1 else 0) n 0 =
    ((n / 2 : ℕ) : ℝ) * (n - (n / 2 : ℕ)) / (n * (n - 1)) := by
  obtain ⟨h1, h2⟩ := rank_optimal (fun r ↦ if r = 1 then 1 else 0) n
  obtain ⟨p1, p2⟩ := postdoc_optimal hn
  rw [← p1]
  apply le_antisymm
  · rw [← h1, E_reward_second]
    exact p2 _ (adapted_optRule _ n)
  · rw [← E_reward_second]
    exact h2 _ (adapted_postdocRule _)

end Secretary
