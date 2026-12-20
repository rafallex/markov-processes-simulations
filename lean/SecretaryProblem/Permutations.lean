/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.Chain

/-!
# Where the transition probabilities come from: uniformly random rankings

Definition 2.1 of the report takes the true ranking `X = (X₁, …, Xₙ)` to be uniform over
the permutations of `{1, …, n}`. Here a ranking is a permutation `σ : Perm (Fin n)`: the
item at position `k` (time `k + 1`) has rank `σ k`, and rank `0` is the best. Every
probability is a count of permutations divided by `n!`.

The report derives its transition probabilities by counting permutations. This file proves
those counts:

* `prob_isBest`: `P(X_t = 1) = 1/n`;
* `prob_isCand`: `P(item t is a candidate) = 1/t`;
* `condProb_isBest`: Equation (1), `P(X_t = 1 | item t is a candidate) = t/n`;
* `condProb_nextCand`: Equation (3), the next candidate after `t` is at `t'` with
  probability `t / (t'(t'-1))`;
* `condProb_noCandAfter`: after rejecting a candidate at `t`, no later candidate appears
  (we lose) with probability `t/n`;
* `markov_property`, `markov_property_noCandAfter`, `markov_property_isBest`: the
  next-candidate probability, the probability `t/n` that no later candidate appears and the
  probability `t/n` that a candidate is the best stay the same when we condition on the whole
  history of candidates up to time `t`, which is the Markov property claimed in Section 2
  (the selection-phase step to `L`, `1 - t/n`, is the complement of the last);
* `markov_property_local` and its variants: the same holds when we condition on anything
  about the relative order of the first `t` items;
* `P_eq_condProb_*`: the four formula cases of Equation (4) out of a candidate state are
  exactly these conditional probabilities (the `0` and `1` entries hold by the definition
  of `P`).

The main tool is `peel`: a ranking of `m + 1` items is the same as the rank of the last item
together with the relative order of the first `m` items.
-/

open Finset Equiv
open scoped Nat

namespace Secretary

/-! ### Candidates and the best item -/

/-- `IsCand σ k`: the item at position `k` (time `k + 1`) is a candidate, i.e. it is better
than every item before it. -/
def IsCand {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ h : k < n, ∀ j : Fin n, (j : ℕ) ≤ k → σ ⟨k, h⟩ ≤ σ j

/-- `IsBest σ k`: the item at position `k` is the best of all `n` items (`X_{k+1} = 1`). -/
def IsBest {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ h : k < n, (σ ⟨k, h⟩ : ℕ) = 0

/-- `NoCandAfter σ k`: no candidate appears after position `k`. -/
def NoCandAfter {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ j, k < j → ¬ IsCand σ j

/-- `NextCand σ k k'`: for `k < k'`, the first candidate after position `k` is at position
`k'`. (For `k' ≤ k` it reduces to `IsCand σ k'`; every counting or probability result about
`NextCand` assumes `k < k'`.) -/
def NextCand {n : ℕ} (σ : Perm (Fin n)) (k k' : ℕ) : Prop :=
  IsCand σ k' ∧ ∀ j, k < j → j < k' → ¬ IsCand σ j

/-- `candSet σ k`: the positions `j ≤ k` that are candidates. Knowing it is knowing the
history `T₀, T₁, …, Tᵢ` of the chain up to time `k + 1`. -/
noncomputable def candSet {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) : Finset ℕ := by
  classical exact (range (k + 1)).filter (fun j => IsCand σ j)

lemma IsCand.lt {n : ℕ} {σ : Perm (Fin n)} {k : ℕ} (h : IsCand σ k) : k < n := h.1

lemma not_isCand_of_le {n : ℕ} (σ : Perm (Fin n)) {k : ℕ} (hk : n ≤ k) : ¬ IsCand σ k :=
  fun h => absurd h.lt (by omega)

/-- The best item is a candidate after which no other candidate appears, and conversely. -/
lemma isBest_iff {n : ℕ} (σ : Perm (Fin n)) (k : ℕ) :
    IsBest σ k ↔ IsCand σ k ∧ NoCandAfter σ k := by
  constructor
  · rintro ⟨hk, h0⟩
    refine ⟨⟨hk, fun j _ => ?_⟩, fun j hj hc => ?_⟩
    · rw [Fin.le_iff_val_le_val, h0]; exact Nat.zero_le _
    · obtain ⟨hjn, hc⟩ := hc
      have h := hc ⟨k, hk⟩ (by simp only; omega)
      rw [Fin.le_iff_val_le_val, h0] at h
      have hval : σ ⟨j, hjn⟩ = σ ⟨k, hk⟩ := Fin.ext (by omega)
      have := congrArg Fin.val (σ.injective hval)
      simp only at this
      omega
  · rintro ⟨⟨hk, hc⟩, hno⟩
    refine ⟨hk, ?_⟩
    have hn : 0 < n := by omega
    set b := σ.symm ⟨0, hn⟩ with hb
    have hσb : σ b = ⟨0, hn⟩ := by simp [hb]
    have hbk : (b : ℕ) ≤ k := by
      by_contra hlt
      push Not at hlt
      refine hno b hlt ⟨b.isLt, fun j _ => ?_⟩
      rw [Fin.eta, hσb, Fin.le_iff_val_le_val]
      exact Nat.zero_le _
    have h := hc b hbk
    rw [hσb, Fin.le_iff_val_le_val] at h
    simpa using h

/-! ### Peeling off the last item -/

section Peel

variable {m : ℕ}

/-- The ranking whose last item has rank `v` and whose first `m` items are in relative
order `π`. -/
def insFun (v : Fin (m + 1)) (π : Perm (Fin m)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases v (fun i => v.succAbove (π i))

@[simp] lemma insFun_last (v : Fin (m + 1)) (π : Perm (Fin m)) :
    insFun v π (Fin.last m) = v := by
  simp [insFun]

@[simp] lemma insFun_castSucc (v : Fin (m + 1)) (π : Perm (Fin m)) (i : Fin m) :
    insFun v π i.castSucc = v.succAbove (π i) := by
  simp [insFun]

lemma insFun_injective (v : Fin (m + 1)) (π : Perm (Fin m)) :
    Function.Injective (insFun v π) := by
  intro x y hxy
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => rfl
    | cast j =>
      rw [insFun_last, insFun_castSucc] at hxy
      exact absurd hxy.symm (Fin.succAbove_ne v (π j))
  | cast i =>
    induction y using Fin.lastCases with
    | last =>
      rw [insFun_last, insFun_castSucc] at hxy
      exact absurd hxy (Fin.succAbove_ne v (π i))
    | cast j =>
      rw [insFun_castSucc, insFun_castSucc] at hxy
      rw [π.injective (Fin.succAbove_right_injective hxy)]

/-- `insFun` as a permutation. -/
noncomputable def ins (v : Fin (m + 1)) (π : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  Equiv.ofBijective (insFun v π) (Finite.injective_iff_bijective.mp (insFun_injective v π))

@[simp] lemma ins_apply (v : Fin (m + 1)) (π : Perm (Fin m)) (x : Fin (m + 1)) :
    ins v π x = insFun v π x := rfl

lemma ins_injective2 :
    Function.Injective (fun q : Fin (m + 1) × Perm (Fin m) => ins q.1 q.2) := by
  rintro ⟨v, π⟩ ⟨v', π'⟩ h
  have h1 : v = v' := by
    have := congrArg (fun σ : Perm (Fin (m + 1)) => σ (Fin.last m)) h
    simpa using this
  subst h1
  have h2 : π = π' := by
    refine Equiv.ext fun i => ?_
    have := congrArg (fun σ : Perm (Fin (m + 1)) => σ i.castSucc) h
    simp only [ins_apply, insFun_castSucc] at this
    exact Fin.succAbove_right_injective this
  rw [h2]

/-- **Peeling.** A ranking of `m + 1` items is the same thing as the rank of the last item
together with the relative order of the first `m` items. -/
noncomputable def peel : Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ins_injective2, by simp [Fintype.card_perm, Nat.factorial_succ]⟩)

lemma peel_apply (q : Fin (m + 1) × Perm (Fin m)) : peel q = ins q.1 q.2 := rfl

/-- The relative order of the first `m` items of a ranking of `m + 1` items. -/
noncomputable def res (σ : Perm (Fin (m + 1))) : Perm (Fin m) := (peel.symm σ).2

lemma peel_symm_fst (σ : Perm (Fin (m + 1))) : (peel.symm σ).1 = σ (Fin.last m) := by
  obtain ⟨⟨v, π⟩, rfl⟩ := peel.surjective σ
  rw [Equiv.symm_apply_apply, peel_apply]
  simp

lemma apply_castSucc (σ : Perm (Fin (m + 1))) (i : Fin m) :
    σ i.castSucc = (σ (Fin.last m)).succAbove (res σ i) := by
  obtain ⟨⟨v, π⟩, rfl⟩ := peel.surjective σ
  rw [res, Equiv.symm_apply_apply, peel_apply]
  simp

/-- The first `m` items keep their relative order. -/
lemma res_le_iff (σ : Perm (Fin (m + 1))) (i j : Fin m) :
    σ i.castSucc ≤ σ j.castSucc ↔ res σ i ≤ res σ j := by
  rw [apply_castSucc, apply_castSucc]
  exact (Fin.strictMono_succAbove _).le_iff_le

lemma isCand_iff_res (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    IsCand σ k ↔ IsCand (res σ) k := by
  constructor
  · rintro ⟨h, hσ⟩
    refine ⟨hk, fun j hj => ?_⟩
    have := hσ j.castSucc hj
    rw [show (⟨k, h⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).castSucc from rfl, res_le_iff] at this
    exact this
  · rintro ⟨h, hπ⟩
    refine ⟨by omega, fun j hj => ?_⟩
    have hj' : (j : ℕ) < m := by omega
    have := hπ ⟨j, hj'⟩ hj
    rw [← res_le_iff] at this
    exact this

lemma isCand_last_iff (σ : Perm (Fin (m + 1))) :
    IsCand σ m ↔ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0 := by
  constructor
  · rintro ⟨h, hσ⟩
    have := hσ (σ.symm 0) (Fin.is_le _)
    rw [Equiv.apply_symm_apply] at this
    have h0 := Fin.le_zero_iff.mp this
    rw [show (⟨m, h⟩ : Fin (m + 1)) = Fin.last m from rfl] at h0
    rw [h0]; rfl
  · intro h0
    refine ⟨by omega, fun j _ => ?_⟩
    rw [show (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, Fin.le_iff_val_le_val, h0]
    exact Nat.zero_le _

lemma noCandAfter_iff_res (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    NoCandAfter σ k ↔ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) ≠ 0 ∧ NoCandAfter (res σ) k := by
  constructor
  · intro h
    refine ⟨fun h0 => h m hk ((isCand_last_iff σ).mpr h0), fun j hj hc => ?_⟩
    exact h j hj ((isCand_iff_res σ hc.lt).mpr hc)
  · rintro ⟨h0, h⟩ j hj hc
    rcases lt_trichotomy j m with hjm | rfl | hjm
    · exact h j hj ((isCand_iff_res σ hjm).mp hc)
    · exact h0 ((isCand_last_iff σ).mp hc)
    · exact not_isCand_of_le σ (by omega) hc

lemma nextCand_iff_res (σ : Perm (Fin (m + 1))) {k k' : ℕ} (hk' : k' < m) :
    NextCand σ k k' ↔ NextCand (res σ) k k' := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨(isCand_iff_res σ hk').mp hc,
      fun j hj hjk hcj => h j hj hjk ((isCand_iff_res σ (by omega)).mpr hcj)⟩
  · rintro ⟨hc, h⟩
    exact ⟨(isCand_iff_res σ hk').mpr hc,
      fun j hj hjk hcj => h j hj hjk ((isCand_iff_res σ (by omega)).mp hcj)⟩

lemma nextCand_last_iff (σ : Perm (Fin (m + 1))) {k : ℕ} :
    NextCand σ k m ↔ ((σ (Fin.last m) : Fin (m + 1)) : ℕ) = 0 ∧ NoCandAfter (res σ) k := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨(isCand_last_iff σ).mp hc,
      fun j hj hcj => h j hj hcj.lt ((isCand_iff_res σ hcj.lt).mpr hcj)⟩
  · rintro ⟨h0, h⟩
    exact ⟨(isCand_last_iff σ).mpr h0,
      fun j hj hjm hcj => h j hj ((isCand_iff_res σ hjm).mp hcj)⟩

lemma candSet_res (σ : Perm (Fin (m + 1))) {k : ℕ} (hk : k < m) :
    candSet σ k = candSet (res σ) k := by
  classical
  unfold candSet
  apply Finset.filter_congr
  intro j hj
  exact isCand_iff_res σ (by simp at hj; omega)

end Peel

lemma noCandAfter_self {k : ℕ} (σ : Perm (Fin (k + 1))) : NoCandAfter σ k :=
  fun _ hj hc => not_isCand_of_le σ (by omega) hc

/-! ### Counting rankings -/

/-- `N n E`: the number of rankings of `n` items with property `E`. -/
noncomputable def N (n : ℕ) (E : Perm (Fin n) → Prop) : ℕ := Nat.card {σ : Perm (Fin n) // E σ}

lemma N_congr {n : ℕ} {E F : Perm (Fin n) → Prop} (h : ∀ σ, E σ ↔ F σ) : N n E = N n F :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

lemma N_true (n : ℕ) : N n (fun _ => True) = n ! := by
  rw [N, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

lemma N_peel {m : ℕ} (A : Perm (Fin m) → Prop) (B : Fin (m + 1) → Prop) :
    N (m + 1) (fun σ => B (σ (Fin.last m)) ∧ A (res σ)) = Nat.card {v // B v} * N m A := by
  rw [N, N, ← Nat.card_prod]
  apply Nat.card_congr
  refine (peel.symm.subtypeEquiv (q := fun c => B c.1 ∧ A c.2) fun σ => ?_).trans
    Equiv.subtypeProdEquivProd
  rw [peel_symm_fst]
  rfl

lemma card_val_eq_zero (m : ℕ) : Nat.card {v : Fin (m + 1) // (v : ℕ) = 0} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ => (Fin.val_eq_zero_iff (n := m + 1)))]
  simp

lemma card_val_ne_zero (m : ℕ) : Nat.card {v : Fin (m + 1) // (v : ℕ) ≠ 0} = m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    (not_congr (Fin.val_eq_zero_iff (n := m + 1))))]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

lemma card_true (m : ℕ) : Nat.card {_v : Fin (m + 1) // True} = m + 1 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
  simp

/-- A family of events, one for each number of items, that depends only on the relative order
of the items before position `a` (once there are at least `a` items). -/
def Local (a : ℕ) (A : ∀ n, Perm (Fin n) → Prop) : Prop :=
  ∀ m, a ≤ m → ∀ σ : Perm (Fin (m + 1)), A (m + 1) σ ↔ A m (res σ)

lemma N_local_succ {a : ℕ} {A : ∀ n, Perm (Fin n) → Prop} (hA : Local a A) {m : ℕ}
    (hm : a ≤ m) : N (m + 1) (A (m + 1)) = (m + 1) * N m (A m) := by
  have h1 : N (m + 1) (A (m + 1)) = N (m + 1) (fun σ => True ∧ A m (res σ)) :=
    N_congr fun σ => by rw [hA m hm σ, true_and]
  have h2 := N_peel (A m) (fun _ => True)
  beta_reduce at h2
  rw [h1, h2, card_true]

lemma local_isCand (k : ℕ) : Local (k + 1) (fun _ σ => IsCand σ k) :=
  fun _ hm σ => isCand_iff_res σ (by omega)

lemma local_candSet (k : ℕ) (C : Finset ℕ) : Local (k + 1) (fun _ σ => candSet σ k = C) :=
  fun _ hm σ => by
    change candSet σ k = C ↔ candSet (res σ) k = C
    rw [candSet_res σ (by omega)]

/-- `N(candidate at position k) · (k + 1) = n!`. -/
theorem N_isCand_mul {k : ℕ} : ∀ n, k + 1 ≤ n → N n (fun σ => IsCand σ k) * (k + 1) = n ! := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : N (k + 1) (fun σ => IsCand σ k)
        = N (k + 1) (fun σ => ((σ (Fin.last k) : Fin (k + 1)) : ℕ) = 0 ∧ True) :=
      N_congr fun σ => by rw [isCand_last_iff, and_true]
    have h2 := N_peel (fun _ => True) (fun v : Fin (k + 1) => (v : ℕ) = 0)
    beta_reduce at h2
    rw [h1, h2, card_val_eq_zero, N_true, one_mul, Nat.factorial_succ, mul_comm]
  | succ m hm ih =>
    have h := N_local_succ (local_isCand k) hm
    beta_reduce at h
    rw [h, Nat.factorial_succ, mul_assoc, ih]

/-- After position `k`, no candidate appears with probability `(k + 1)/n`, whatever we know
about the relative order of the first `k + 1` items. -/
theorem N_noCandAfter {k : ℕ} {A : ∀ n, Perm (Fin n) → Prop} (hA : Local (k + 1) A) :
    ∀ n, k + 1 ≤ n → N n (fun σ => A n σ ∧ NoCandAfter σ k) * n = N n (A n) * (k + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [N_congr fun σ => and_iff_left (noCandAfter_self σ)]
  | succ m hm ih =>
    have h1 : N (m + 1) (fun σ => A (m + 1) σ ∧ NoCandAfter σ k)
        = N (m + 1) (fun σ => ((σ (Fin.last m) : Fin (m + 1)) : ℕ) ≠ 0 ∧
            (A m (res σ) ∧ NoCandAfter (res σ) k)) :=
      N_congr fun σ => by rw [hA m hm σ, noCandAfter_iff_res σ (by omega)]; tauto
    have h2 := N_peel (fun π => A m π ∧ NoCandAfter π k) (fun v : Fin (m + 1) => (v : ℕ) ≠ 0)
    beta_reduce at h2
    have h3 := N_local_succ hA hm
    rw [h1, h2, card_val_ne_zero, h3, mul_comm m, ih]
    ring

/-- The first candidate after position `k` is at position `k'` with probability
`(k + 1) / ((k' + 1) k')`, whatever we know about the relative order of the first `k + 1`
items. -/
theorem N_nextCand {k k' : ℕ} (hkk : k < k') {A : ∀ n, Perm (Fin n) → Prop}
    (hA : Local (k + 1) A) :
    ∀ n, k' + 1 ≤ n →
      N n (fun σ => A n σ ∧ NextCand σ k k') * ((k' + 1) * k') = N n (A n) * (k + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : N (k' + 1) (fun σ => A (k' + 1) σ ∧ NextCand σ k k')
        = N (k' + 1) (fun σ => ((σ (Fin.last k') : Fin (k' + 1)) : ℕ) = 0 ∧
            (A k' (res σ) ∧ NoCandAfter (res σ) k)) :=
      N_congr fun σ => by rw [hA k' (by omega) σ, nextCand_last_iff σ]; tauto
    have h2 := N_peel (fun π => A k' π ∧ NoCandAfter π k) (fun v : Fin (k' + 1) => (v : ℕ) = 0)
    beta_reduce at h2
    have h3 := N_local_succ hA (show k + 1 ≤ k' by omega)
    have h4 := N_noCandAfter hA k' (by omega)
    rw [h1, h2, card_val_eq_zero, one_mul, h3, mul_comm (k' + 1) k', ← mul_assoc, h4]
    ring
  | succ m hm ih =>
    have hG : Local (k' + 1) (fun n σ => A n σ ∧ NextCand σ k k') := fun m' hm' σ => by
      change A (m' + 1) σ ∧ NextCand σ k k' ↔ A m' (res σ) ∧ NextCand (res σ) k k'
      rw [hA m' (by omega) σ, nextCand_iff_res σ (by omega)]
    have h1 := N_local_succ hG hm
    have h2 := N_local_succ hA (show k + 1 ≤ m by omega)
    beta_reduce at h1
    rw [h1, h2, mul_assoc, ih]
    ring

lemma N_isCand_pos {n k : ℕ} (hk : k < n) : 0 < N n (fun σ => IsCand σ k) := by
  have h := N_isCand_mul n hk
  rcases Nat.eq_zero_or_pos (N n (fun σ => IsCand σ k)) with h0 | h0
  · rw [h0, zero_mul] at h; exact absurd h.symm (Nat.factorial_ne_zero n)
  · exact h0

/-! ### Probabilities -/

/-- The probability of `E` when the ranking is uniform over all `n!` permutations. -/
noncomputable def prob (n : ℕ) (E : Perm (Fin n) → Prop) : ℝ := N n E / (n ! : ℝ)

/-- The conditional probability of `F` given `E`. -/
noncomputable def condProb (n : ℕ) (E F : Perm (Fin n) → Prop) : ℝ :=
  N n (fun σ => E σ ∧ F σ) / N n E

/-- If `N(E ∧ F) · b = N(E) · a` with `N(E) > 0`, then `P(F | E) = a / b`. -/
lemma condProb_eq_of_mul {n : ℕ} {E F : Perm (Fin n) → Prop} {a b : ℕ}
    (hE : 0 < N n E) (hb : 0 < b) (h : N n (fun σ => E σ ∧ F σ) * b = N n E * a) :
    condProb n E F = (a : ℝ) / b := by
  unfold condProb
  have hE' : (0 : ℝ) < N n E := by exact_mod_cast hE
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_eq_div_iff hE'.ne' hb'.ne']
  have : ((N n (fun σ => E σ ∧ F σ) : ℕ) : ℝ) * b = (N n E : ℝ) * a := by exact_mod_cast h
  linarith

/-- `P(item k + 1 is a candidate) = 1/(k + 1)`. -/
theorem prob_isCand {n k : ℕ} (hk : k < n) : prob n (fun σ => IsCand σ k) = 1 / (k + 1) := by
  have h := N_isCand_mul n hk
  unfold prob
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have : ((N n (fun σ => IsCand σ k) : ℕ) : ℝ) * (k + 1) = n ! := by exact_mod_cast h
  linarith

/-- `P(X_{k+1} = 1) = 1/n`: each item is the best one with probability `1/n`. -/
theorem prob_isBest {n k : ℕ} (hk : k < n) : prob n (fun σ => IsBest σ k) = 1 / n := by
  have h := N_noCandAfter (local_isCand k) n hk
  beta_reduce at h
  rw [N_isCand_mul n hk] at h
  rw [← N_congr fun σ => isBest_iff σ k] at h
  unfold prob
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_eq_div_iff (by positivity) hn.ne']
  have : ((N n (fun σ => IsBest σ k) : ℕ) : ℝ) * n = n ! := by exact_mod_cast h
  linarith

/-- **Equation (1).** A candidate at time `t = k + 1` is the best item with probability
`t/n`. -/
theorem condProb_isBest {n k : ℕ} (hk : k < n) :
    condProb n (fun σ => IsCand σ k) (fun σ => IsBest σ k) = f n (k + 1) := by
  have h := N_noCandAfter (local_isCand k) n hk
  beta_reduce at h
  have hcongr : N n (fun σ => IsCand σ k ∧ IsBest σ k)
      = N n (fun σ => IsCand σ k ∧ NoCandAfter σ k) :=
    N_congr fun σ => by rw [isBest_iff]; tauto
  rw [condProb_eq_of_mul (a := k + 1) (b := n) (N_isCand_pos hk) (by omega) (by rw [hcongr, h]), f]

/-- After rejecting a candidate at time `t = k + 1`, no later candidate appears (so we lose)
with probability `t/n`: the entry `p_{t,L} = t/n` of the report. -/
theorem condProb_noCandAfter {n k : ℕ} (hk : k < n) :
    condProb n (fun σ => IsCand σ k) (fun σ => NoCandAfter σ k) = f n (k + 1) := by
  have h := N_noCandAfter (local_isCand k) n hk
  beta_reduce at h
  rw [condProb_eq_of_mul (a := k + 1) (b := n) (N_isCand_pos hk) (by omega) h, f]

/-- **Equation (3).** After a candidate at time `t = k + 1`, the next candidate is at time
`t' = k' + 1` with probability `t / (t' (t' - 1))`. -/
theorem condProb_nextCand {n k k' : ℕ} (hkk : k < k') (hk' : k' < n) :
    condProb n (fun σ => IsCand σ k) (fun σ => NextCand σ k k') = p (k + 1) (k' + 1) := by
  have h := N_nextCand hkk (local_isCand k) n hk'
  beta_reduce at h
  rw [condProb_eq_of_mul (a := k + 1) (b := (k' + 1) * k') (N_isCand_pos (by omega))
    (Nat.mul_pos (by omega) (by omega)) h, p]
  push_cast
  ring

/-- **The Markov property.** Conditioning on the whole history of candidates up to time
`t = k + 1` (the set `C` of candidate positions `≤ k`; when `k ∈ C` this is the chain's
history `T₀, …, Tᵢ` with `Tᵢ = t`) gives the same next-candidate probability
`t / (t'(t' - 1))` as conditioning only on item `t` being a candidate, which is the event
the report uses for `Tᵢ = t` in Eq (2). -/
theorem markov_property {n k k' : ℕ} (hkk : k < k') (hk' : k' < n) (C : Finset ℕ)
    (hC : 0 < N n (fun σ => candSet σ k = C)) :
    condProb n (fun σ => candSet σ k = C) (fun σ => NextCand σ k k')
      = condProb n (fun σ => IsCand σ k) (fun σ => NextCand σ k k') := by
  rw [condProb_nextCand hkk hk']
  have h := N_nextCand hkk (local_candSet k C) n hk'
  beta_reduce at h
  rw [condProb_eq_of_mul (a := k + 1) (b := (k' + 1) * k') hC
    (Nat.mul_pos (by omega) (by omega)) h, p]
  push_cast
  ring

/-- The Markov property for the step to `L` from the observation phase: given the history,
no later candidate appears with probability `t/n`. -/
theorem markov_property_noCandAfter {n k : ℕ} (hk : k < n) (C : Finset ℕ)
    (hC : 0 < N n (fun σ => candSet σ k = C)) :
    condProb n (fun σ => candSet σ k = C) (fun σ => NoCandAfter σ k) = f n (k + 1) := by
  have h := N_noCandAfter (local_candSet k C) n hk
  beta_reduce at h
  rw [condProb_eq_of_mul (a := k + 1) (b := n) hC (by omega) h, f]

/-- The Markov property for the step to `W` from the selection phase: if the history says
that item `t = k + 1` is a candidate, it is the best item with probability `t/n`. -/
theorem markov_property_isBest {n k : ℕ} (hk : k < n) (C : Finset ℕ) (hkC : k ∈ C)
    (hC : 0 < N n (fun σ => candSet σ k = C)) :
    condProb n (fun σ => candSet σ k = C) (fun σ => IsBest σ k) = f n (k + 1) := by
  rw [← markov_property_noCandAfter hk C hC]
  unfold condProb
  congr 2
  apply N_congr
  intro σ
  constructor
  · rintro ⟨hσ, hb⟩; exact ⟨hσ, ((isBest_iff σ k).mp hb).2⟩
  · rintro ⟨hσ, hno⟩
    refine ⟨hσ, (isBest_iff σ k).mpr ⟨?_, hno⟩⟩
    have : k ∈ candSet σ k := hσ ▸ hkC
    unfold candSet at this
    simp only [mem_filter] at this
    exact this.2

/-- **The Markov property, given everything seen by time `t`.** Conditioning on any event `A`
that depends only on the relative order of the first `k + 1` items (for example that whole
order) leaves the next-candidate probability at `t / (t'(t' - 1))`. The two theorems below do
the same for the steps to `L` and `W`. -/
theorem markov_property_local {n k k' : ℕ} (hkk : k < k') (hk' : k' < n)
    {A : ∀ m, Perm (Fin m) → Prop} (hA : Local (k + 1) A) (hpos : 0 < N n (A n)) :
    condProb n (A n) (fun σ => NextCand σ k k') = p (k + 1) (k' + 1) := by
  have h := N_nextCand hkk hA n hk'
  rw [condProb_eq_of_mul (a := k + 1) (b := (k' + 1) * k') hpos
    (Nat.mul_pos (by omega) (by omega)) h, p]
  push_cast
  ring

/-- The same for the step to `L`: given any information about the relative order of the
first `k + 1` items, no later candidate appears with probability `t/n`. -/
theorem markov_property_local_noCandAfter {n k : ℕ} (hk : k < n)
    {A : ∀ m, Perm (Fin m) → Prop} (hA : Local (k + 1) A) (hpos : 0 < N n (A n)) :
    condProb n (A n) (fun σ => NoCandAfter σ k) = f n (k + 1) := by
  have h := N_noCandAfter hA n hk
  rw [condProb_eq_of_mul (a := k + 1) (b := n) hpos (by omega) h, f]

/-- The same for the step to `W`: given any information about the relative order of the
first `k + 1` items that makes item `t = k + 1` a candidate, it is the best item with
probability `t/n`. -/
theorem markov_property_local_isBest {n k : ℕ} (hk : k < n)
    {A : ∀ m, Perm (Fin m) → Prop} (hA : Local (k + 1) A) (hAc : ∀ σ, A n σ → IsCand σ k)
    (hpos : 0 < N n (A n)) :
    condProb n (A n) (fun σ => IsBest σ k) = f n (k + 1) := by
  rw [← markov_property_local_noCandAfter hk hA hpos]
  unfold condProb
  congr 2
  apply N_congr
  intro σ
  constructor
  · rintro ⟨hσ, hb⟩; exact ⟨hσ, ((isBest_iff σ k).mp hb).2⟩
  · rintro ⟨hσ, hno⟩; exact ⟨hσ, (isBest_iff σ k).mpr ⟨hAc σ hσ, hno⟩⟩

/-- `N(E) = N(E ∧ F) + N(E ∧ ¬F)`. -/
lemma N_split {n : ℕ} (E F : Perm (Fin n) → Prop) :
    N n E = N n (fun σ => E σ ∧ F σ) + N n (fun σ => E σ ∧ ¬ F σ) := by
  classical
  unfold N
  rw [← Nat.card_congr (Equiv.sumCompl (fun x : {σ // E σ} => F x.val)), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter E F),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter E (fun σ => ¬ F σ))]

/-! ### The formula entries of the transition matrix are these conditional probabilities -/

/-- Observation phase, to the next candidate:
`P_{t,t'} = P(next candidate at t' | candidate at t)`. -/
theorem P_eq_condProb_cand {n s : ℕ} (i j : Fin n) (hs : (i : ℕ) + 1 ≤ s) (hij : i < j) :
    P n s (Sum.inl i) (Sum.inl j)
      = condProb n (fun σ => IsCand σ i) (fun σ => NextCand σ i j) := by
  rw [condProb_nextCand hij j.isLt]
  simp only [P, hs, true_and, Fin.lt_def.mp hij, ite_true]

/-- Observation phase, to `L`: `P_{t,L} = P(no later candidate | candidate at t)`. -/
theorem P_eq_condProb_obs_L {n s : ℕ} (i : Fin n) (hs : (i : ℕ) + 1 ≤ s) :
    P n s (Sum.inl i) L = condProb n (fun σ => IsCand σ i) (fun σ => NoCandAfter σ i) := by
  rw [condProb_noCandAfter i.isLt]
  simp only [P, hs, ite_true]

/-- Selection phase, to `W`: `P_{t,W} = P(X_t = 1 | candidate at t)`. -/
theorem P_eq_condProb_sel_W {n s : ℕ} (i : Fin n) (hs : s < (i : ℕ) + 1) :
    P n s (Sum.inl i) W = condProb n (fun σ => IsCand σ i) (fun σ => IsBest σ i) := by
  rw [condProb_isBest i.isLt]
  simp only [P, show ¬ (i : ℕ) + 1 ≤ s by omega, ite_false]

/-- Selection phase, to `L`: `P_{t,L} = P(X_t ≠ 1 | candidate at t)`. -/
theorem P_eq_condProb_sel_L {n s : ℕ} (i : Fin n) (hs : s < (i : ℕ) + 1) :
    P n s (Sum.inl i) L = condProb n (fun σ => IsCand σ i) (fun σ => ¬ IsBest σ i) := by
  have hpos := N_isCand_pos i.isLt
  have hsplit := N_split (n := n) (fun σ => IsCand σ (i : ℕ)) (fun σ => IsBest σ (i : ℕ))
  have hW := condProb_isBest i.isLt
  simp only [P, show ¬ (i : ℕ) + 1 ≤ s by omega, ite_false]
  rw [← hW]
  unfold condProb
  have hE : (0 : ℝ) < N n (fun σ => IsCand σ (i : ℕ)) := by exact_mod_cast hpos
  have : (N n (fun σ => IsCand σ (i : ℕ)) : ℝ)
      = N n (fun σ => IsCand σ (i : ℕ) ∧ IsBest σ i)
        + N n (fun σ => IsCand σ (i : ℕ) ∧ ¬ IsBest σ i) := by
    exact_mod_cast hsplit
  field_simp
  linarith

end Secretary
