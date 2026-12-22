/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.RankReward

/-!
# Picking the item of a given rank: when is it strictly harder?

Let `p(k, n)` be the best chance of stopping exactly at the `k`-th best of `n` items, over all
rules that only see relative ranks (`bestProb`, `bestProb_isGreatest`). Lin, Hsiau and Yao
(*Optimal selection of the k-th best candidate*, Probab. Engrg. Inform. Sci. 33 (2019)) prove
(Theorem 3.2)

1. `p(k, n) ≥ p(k, n + 1)`,
2. `p(k, n) ≥ p(k + 1, n + 1)`,
3. `p(k, ∞) ≥ p(k + 1, ∞)`,

and conjecture that all three are strict. This file proves the inequalities again and settles
the third part of the conjecture. The first two parts are false as stated, but hold in a large
range.

* `bestProbInf_succ_lt`: `p(k + 1, ∞) < p(k, ∞)` for every `k`. `explicit_gap` gives a bound.
* `not_always_strict`, `bestProb_two_tie`: `p(2, 3) = p(2, 4) = p(3, 4)`, and
  `p(2, n) = p(2, n + 1)` for every odd `n ≥ 3`. This follows from the known formula for `p(2, n)`,
  see `Ties.lean`.
* `bestProb_succ_lt`: `p(k, n + 1) < p(k, n)` for `1 ≤ k ≤ n` if `(k - 1) (k - 2) > 2 (n - 2)`.
* `bestProb_diag_lt`: `p(k + 1, n + 1) < p(k, n)` for `1 ≤ k ≤ n` if
  `(n - k) (n - k - 1) > 2 (n - 2)`.

The method starts from the comparison in their proof: add a worthless item at a random place, and
let one player know this place and the other not. (They add a worst item; here it is a new best
item.) `gap` measures what it is worth to know this place. It satisfies a recursion (`gap_succ`)
in which every term is nonnegative, and a term is positive when the place of the new item decides
whether to stop.
-/

open Finset Equiv

namespace Secretary.ExactRank

/-! ### The chance of reaching a given final rank -/

/-- Reward `1` for the item of final rank `K` (`K` items are better), else `0`. -/
def only (K : ℕ) : ℕ → ℝ := fun r ↦ if r = K then 1 else 0

lemma choose_step (K r : ℕ) :
    ((K.choose (r + 1) : ℕ) : ℝ) * (r + 1) = K.choose r * ((K : ℝ) - r) := by
  rcases le_or_gt r K with h | h
  · have h1 := Nat.choose_succ_right_eq K r
    rw [← Nat.cast_sub h]
    exact_mod_cast h1
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]

/-- Closed form: the chance that an item with relative rank `r` among `r + s + 1` items ends up
with exactly `K` better and `N` worse items. -/
lemma pay_closed (K N : ℕ) : ∀ d r s, r + s + 1 + d = K + N + 1 →
    pay (only K) d (r + s + 1) r * ((K + N + 1).choose (r + s + 1) : ℕ) =
      (K.choose r : ℕ) * (N.choose s : ℕ) := by
  intro d
  induction d with
  | zero =>
    intro r s h
    have hs : r + s = K + N := by omega
    rw [pay, show r + s + 1 = K + N + 1 by omega, Nat.choose_self, only]
    rcases lt_trichotomy r K with h1 | h1 | h1
    · rw [ite_eq_right h1.ne, Nat.choose_eq_zero_of_lt (show N < s by omega)]; simp
    · subst h1
      obtain rfl : s = N := by omega
      simp
    · rw [ite_eq_right h1.ne', Nat.choose_eq_zero_of_lt h1]; simp
  | succ d ih =>
    intro r s h
    have h1 := ih (r + 1) s (by omega)
    have h2 := ih r (s + 1) (by omega)
    rw [show r + 1 + s + 1 = r + s + 1 + 1 by ring] at h1
    rw [show r + (s + 1) + 1 = r + s + 1 + 1 by ring] at h2
    have c1 := choose_step K r
    have c2 := choose_step N s
    have c3 := choose_step (K + N + 1) (r + s + 1)
    have hd : ((K + N + 1 : ℕ) : ℝ) - ((r + s + 1 : ℕ) : ℝ) = d + 1 := by
      rw [← h]; push_cast; ring
    rw [hd] at c3
    have hK : ((K : ℝ) - r) + (N - s) = d + 1 := by
      have : ((r + s + 1 + (d + 1) : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by rw [h]
      push_cast at this; linarith
    have hd0 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hm0 : ((r + s + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hd0
    rw [mul_assoc, ← c3, pay]
    push_cast at h1 h2 c1 c2 hm0 ⊢
    field_simp
    linear_combination (r + 1 : ℝ) * h1 + (s + 1 : ℝ) * h2 + (N.choose s : ℝ) * c1 +
      (K.choose r : ℝ) * c2 + (K.choose r : ℝ) * (N.choose s : ℝ) * hK

/-- Summation by parts for one step of `pay`. -/
lemma sum_pay_succ (q f : ℕ → ℝ) (d m : ℕ) :
    (∑ r ∈ range m, f r * pay q (d + 1) m r) * (m + 1) =
      ∑ r ∈ range (m + 1), (r * f (r - 1) + ((m : ℝ) - r) * f r) * pay q d (m + 1) r := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ∑ r ∈ range (m + 1), (r * f (r - 1)) * pay q d (m + 1) r =
      ∑ r ∈ range m, ((r : ℝ) + 1) * f r * pay q d (m + 1) (r + 1) := by
    rw [sum_range_succ']
    simp
  have h2 : ∑ r ∈ range (m + 1), (((m : ℝ) - r) * f r) * pay q d (m + 1) r =
      ∑ r ∈ range m, ((m : ℝ) - r) * f r * pay q d (m + 1) r := by
    rw [sum_range_succ]; simp
  simp_rw [add_mul]
  rw [sum_add_distrib, h1, h2, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [pay]
  field_simp

/-- The rank-`K` item is equally likely to be in every place. -/
lemma sum_pay (K N : ℕ) : ∀ d m, m + d = K + N + 1 →
    ∑ r ∈ range m, pay (only K) d m r = m / (K + N + 1) := by
  intro d
  induction d with
  | zero =>
    rintro m h
    obtain rfl : m = K + N + 1 := by omega
    simp only [pay, only]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega))]
    push_cast
    rw [div_self (by positivity)]
  | succ d ih =>
    intro m h
    have h1 := sum_pay_succ (only K) (fun _ ↦ 1) d m
    have h2 := ih (m + 1) (by omega)
    simp only [one_mul, mul_one, add_sub_cancel] at h1
    rw [← mul_sum, h2] at h1
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hm
    rw [h1]; push_cast; ring

/-! ### Basic facts -/

lemma pay_succ (q : ℕ → ℝ) (d m r : ℕ) : pay q (d + 1) m r =
    ((r + 1) * pay q d (m + 1) (r + 1) + ((m : ℝ) - r) * pay q d (m + 1) r) / (m + 1) := by
  rw [pay]

lemma val_succ_mul (q : ℕ → ℝ) (d k : ℕ) : val q (d + 1) k * (k + 1) =
    ∑ r ∈ range (k + 1), max (pay q d (k + 1) r) (val q d (k + 1)) := by
  rw [val, div_mul_cancel₀ _ (by positivity)]

lemma val_mono (q : ℕ → ℝ) (d : ℕ) : ∀ k j, val q d (j + k) ≤ val q (d + k) j := by
  intro k
  induction k generalizing d with
  | zero => intro j; exact le_rfl
  | succ k ih =>
    intro j
    refine (val_succ_le q d (j + k)).trans ((ih (d + 1) j).trans (le_of_eq ?_))
    rw [show d + 1 + k = d + (k + 1) by ring]

lemma only_nonneg (K r : ℕ) : 0 ≤ only K r := by unfold only; split_ifs <;> norm_num

lemma only_le_one (K r : ℕ) : only K r ≤ 1 := by unfold only; split_ifs <;> norm_num

lemma pay_mem {q : ℕ → ℝ} (h0 : ∀ r, 0 ≤ q r) (h1 : ∀ r, q r ≤ 1) :
    ∀ d m r, r ≤ m → 0 ≤ pay q d m r ∧ pay q d m r ≤ 1 := by
  intro d
  induction d with
  | zero => intro m r _; exact ⟨h0 r, h1 r⟩
  | succ d ih =>
    intro m r hr
    obtain ⟨a0, a1⟩ := ih (m + 1) (r + 1) (by omega)
    obtain ⟨b0, b1⟩ := ih (m + 1) r (by omega)
    have hr' : (0 : ℝ) ≤ (m : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hr)
    have hr1 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    rw [pay_succ]
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hr1 a0) (mul_nonneg hr' b0)) (by positivity)
    · rw [div_le_one (by positivity)]
      have := mul_le_mul_of_nonneg_left a1 hr1
      have := mul_le_mul_of_nonneg_left b1 hr'
      linarith

lemma pay_only_of_lt {K : ℕ} : ∀ d m r, K < r → pay (only K) d m r = 0 := by
  intro d
  induction d with
  | zero => intro m r h; simp [pay, only, h.ne']
  | succ d ih =>
    intro m r h
    rw [pay_succ, ih _ _ (by omega), ih _ _ h]
    simp

/-- The target is among the last `d` items with probability `d / n`. -/
lemma val_le_div (K N : ℕ) : ∀ d k, k + d = K + N + 1 →
    val (only K) d k ≤ d / (K + N + 1) := by
  intro d
  induction d with
  | zero => intro k _; simp [val]
  | succ d ih =>
    intro k h
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 := ih (k + 1) (by omega)
    have h2 := sum_pay K N d (k + 1) (by omega)
    rw [val, div_le_iff₀ hk]
    calc ∑ r ∈ range (k + 1), max (pay (only K) d (k + 1) r) (val (only K) d (k + 1))
        ≤ ∑ r ∈ range (k + 1), (pay (only K) d (k + 1) r + d / (K + N + 1)) := by
          refine sum_le_sum fun r hr ↦ ?_
          have hp := (pay_mem (only_nonneg K) (only_le_one K) d (k + 1) r
            (mem_range.mp hr).le).1
          have hq : (0 : ℝ) ≤ d / (K + N + 1) := by positivity
          exact max_le (by linarith) (by linarith)
      _ = ((d + 1 : ℕ) : ℝ) / (K + N + 1) * (k + 1) := by
          rw [sum_add_distrib, h2, sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- Taking the next item blindly already wins with probability `1 / n`. -/
lemma one_div_le_val (K N : ℕ) {d k : ℕ} (h : k + (d + 1) = K + N + 1) :
    1 / ((K : ℝ) + N + 1) ≤ val (only K) (d + 1) k := by
  have h1 := sum_pay K N d (k + 1) (by omega)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [val, le_div_iff₀ hk]
  calc 1 / ((K : ℝ) + N + 1) * (k + 1) = ∑ r ∈ range (k + 1), pay (only K) d (k + 1) r := by
        rw [h1]; push_cast; ring
    _ ≤ _ := sum_le_sum fun r _ ↦ le_max_left _ _

/-! ### A worthless new best item -/

/-- Put a worthless item in front: the old rank `r` becomes rank `r + 1`. -/
def shift (q : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => q r

lemma shift_only (K : ℕ) : shift (only K) = only (K + 1) := by
  funext r
  cases r <;> simp [shift, only]

/-- The new item is among the first `k + 1` with probability `(k + 1) / (k + 1 + d)`. -/
lemma pay_shift (q : ℕ → ℝ) : ∀ d k r : ℕ,
    ((k : ℝ) + 1 + d) * pay (shift q) d (k + 1) r =
      (k + 1) * shift (pay q d k) r + d * pay q (d - 1) (k + 1) r := by
  intro d
  induction d with
  | zero =>
    intro k r
    cases r <;> simp [pay, shift]
  | succ d ih =>
    intro k r
    have h1 := ih (k + 1) (r + 1)
    have h2 := ih (k + 1) r
    have e1 : shift (pay q d (k + 1)) (r + 1) = pay q d (k + 1) r := rfl
    rw [e1] at h1
    have c1 : (d : ℝ) * (((r : ℝ) + 1) * pay q (d - 1) (k + 1 + 1) (r + 1) +
        ((k : ℝ) + 1 - r) * pay q (d - 1) (k + 1 + 1) r) =
          d * (((k : ℝ) + 2) * pay q d (k + 1) r) := by
      cases d with
      | zero => simp
      | succ e =>
        have hk : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        have h3 : pay q (e + 1) (k + 1) r * (((k + 1 : ℕ) : ℝ) + 1) =
            (r + 1) * pay q e (k + 1 + 1) (r + 1) +
              (((k + 1 : ℕ) : ℝ) - r) * pay q e (k + 1 + 1) r := by
          rw [pay_succ, div_mul_cancel₀ _ hk]
        rw [Nat.add_sub_cancel]
        push_cast at h3 ⊢
        linear_combination (-((e : ℝ) + 1)) * h3
    have c2 : ((k : ℝ) + 1) * shift (pay q (d + 1) k) r =
        r * pay q d (k + 1) r + ((k : ℝ) + 1 - r) * shift (pay q d (k + 1)) r := by
      cases r with
      | zero => simp [shift]
      | succ r =>
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        have h3 : pay q (d + 1) k r * ((k : ℝ) + 1) =
            (r + 1) * pay q d (k + 1) (r + 1) + ((k : ℝ) - r) * pay q d (k + 1) r := by
          rw [pay_succ, div_mul_cancel₀ _ hk]
        simp only [shift]
        push_cast
        linear_combination h3
    have hk : (((k + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [c2, pay_succ (shift q), Nat.add_sub_cancel, ← mul_div_assoc, div_eq_iff hk]
    push_cast at h1 h2 ⊢
    linear_combination ((r : ℝ) + 1) * h1 + ((k : ℝ) + 1 - r) * h2 + c1

/-- What it is worth to know the place of the new item, times the number of items. -/
noncomputable def gap (q : ℕ → ℝ) (d k : ℕ) : ℝ :=
  k * val q d (k - 1) + d * val q (d - 1) k - (k + d) * val (shift q) d k

/-- The contribution of relative rank `r` to `gap`. -/
noncomputable def term (q : ℕ → ℝ) (d k r : ℕ) : ℝ :=
  ((k : ℝ) + 1) * max (shift (pay q d k) r) (val q d k) +
    d * max (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1)) -
    ((k : ℝ) + 1 + d) * max (pay (shift q) d (k + 1) r) (val (shift q) d (k + 1))

lemma gap_eq (q : ℕ → ℝ) (d k : ℕ) : ((k : ℝ) + 1 + d) * val (shift q) d (k + 1) =
    ((k : ℝ) + 1) * val q d k + d * val q (d - 1) (k + 1) - gap q d (k + 1) := by
  rw [gap, Nat.add_sub_cancel]
  push_cast
  ring

/-- One step earlier, `gap` is the average of `term` over the relative ranks of the next item. -/
theorem gap_succ (q : ℕ → ℝ) (d k : ℕ) :
    ((k : ℝ) + 1) * gap q (d + 1) k = ∑ r ∈ range (k + 1), term q d k r := by
  have h1 : ∑ r ∈ range (k + 1), max (shift (pay q d k) r) (val q d k) =
      val q d k + k * val q (d + 1) (k - 1) := by
    rw [sum_range_succ']
    have e : ∀ r, shift (pay q d k) (r + 1) = pay q d k r := fun _ ↦ rfl
    have e0 : shift (pay q d k) 0 = 0 := rfl
    simp only [e, e0]
    rw [max_eq_right (val_nonneg q d k)]
    cases k with
    | zero => simp
    | succ k =>
      rw [← val_succ_mul, Nat.add_sub_cancel]
      push_cast; ring
  have h2 : (d : ℝ) * ∑ r ∈ range (k + 1),
      max (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1)) = d * (val q d k * (k + 1)) := by
    cases d with
    | zero => simp
    | succ d => rw [Nat.add_sub_cancel, val_succ_mul]
  have h3 := val_succ_mul (shift q) d k
  simp only [term]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, h1, h2, ← h3, gap,
    Nat.add_sub_cancel]
  push_cast
  ring

lemma term_nonneg {q : ℕ → ℝ} {d k : ℕ} (hg : 0 ≤ gap q d (k + 1)) (r : ℕ) :
    0 ≤ term q d k r := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (shift (pay q d k) r) (val q d k)) hk
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (shift (pay q d k) r) (val q d k)) hk
  have h3 := mul_le_mul_of_nonneg_left
    (le_max_left (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1))) hd
  have h4 := mul_le_mul_of_nonneg_left
    (le_max_right (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1))) hd
  rw [term, sub_nonneg, mul_max_of_nonneg _ _ (by positivity), pay_shift, gap_eq]
  exact max_le (by linarith) (by linarith)

/-- A relative rank at which one goes on passes the gap on. -/
lemma gap_le_term {q : ℕ → ℝ} {d k r : ℕ}
    (h : pay (shift q) d (k + 1) r ≤ val (shift q) d (k + 1)) :
    gap q d (k + 1) ≤ term q d k r := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (shift (pay q d k) r) (val q d k)) hk
  have h4 := mul_le_mul_of_nonneg_left
    (le_max_right (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1))) hd
  rw [term, max_eq_right h, gap_eq]
  linarith

/-- A relative rank at which the place of the new item decides what to do adds to the gap. -/
lemma min_le_term {q : ℕ → ℝ} {d k : ℕ} (hg : 0 ≤ gap q d (k + 1)) (r : ℕ) :
    min (d * (val q (d - 1) (k + 1) - pay q (d - 1) (k + 1) r))
      (((k : ℝ) + 1) * (shift (pay q d k) r - val q d k)) ≤ term q d k r := by
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (shift (pay q d k) r) (val q d k)) hk
  have h4 := mul_le_mul_of_nonneg_left
    (le_max_right (pay q (d - 1) (k + 1) r) (val q (d - 1) (k + 1))) hd
  rw [term, mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 + d), pay_shift, gap_eq,
    mul_sub, mul_sub]
  rcases le_total (((k : ℝ) + 1) * shift (pay q d k) r + d * pay q (d - 1) (k + 1) r)
    (((k : ℝ) + 1) * val q d k + d * val q (d - 1) (k + 1) - gap q d (k + 1)) with h | h
  · rw [max_eq_right h]
    exact (min_le_right _ _).trans (by linarith)
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (by linarith)

theorem gap_nonneg (q : ℕ → ℝ) : ∀ d k, 0 ≤ gap q d k := by
  intro d
  induction d with
  | zero => intro k; simp [gap, val]
  | succ d ih =>
    intro k
    have h : 0 ≤ ((k : ℝ) + 1) * gap q (d + 1) k := by
      rw [gap_succ]
      exact sum_nonneg fun r _ ↦ term_nonneg (ih (k + 1)) r
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h

lemma gap_start (q : ℕ → ℝ) (n : ℕ) :
    gap q (n + 1) 0 = ((n : ℝ) + 1) * (val q n 0 - val (shift q) (n + 1) 0) := by
  rw [gap, Nat.add_sub_cancel]
  push_cast
  ring

/-- **Second inequality of Theorem 3.2:** `p(k + 1, n + 1) ≤ p(k, n)`. -/
theorem val_diag_le (K n : ℕ) : val (only (K + 1)) (n + 1) 0 ≤ val (only K) n 0 := by
  have h := gap_nonneg (only K) (n + 1) 0
  rw [gap_start, shift_only] at h
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

/-! ### Symmetry and the first inequality -/

lemma pay_congr {q q' : ℕ → ℝ} {n : ℕ} (hq : ∀ r < n, q r = q' r) :
    ∀ d m r, m + d = n → r < m → pay q d m r = pay q' d m r := by
  intro d
  induction d with
  | zero => intro m r hm hr; exact hq r (by omega)
  | succ d ih =>
    intro m r hm hr
    rw [pay_succ, pay_succ, ih (m + 1) (r + 1) (by omega) (by omega),
      ih (m + 1) r (by omega) (by omega)]

lemma val_congr {q q' : ℕ → ℝ} {n : ℕ} (hq : ∀ r < n, q r = q' r) :
    ∀ d k, k + d = n → val q d k = val q' d k := by
  intro d
  induction d with
  | zero => intro k _; rfl
  | succ d ih =>
    intro k hk
    rw [val, val, ih (k + 1) (by omega)]
    congr 1
    exact sum_congr rfl fun r hr ↦ by
      rw [pay_congr hq d (k + 1) r (by omega) (mem_range.mp hr)]

/-- The `k`-th best is as hard to pick as the `k`-th worst. -/
lemma val_only_symm (K N : ℕ) : val (only K) (K + N + 1) 0 = val (only N) (K + N + 1) 0 := by
  rw [← val_reverse_aux (only N) (n := K + N + 1) (K + N + 1) 0 (by omega)]
  refine val_congr (n := K + N + 1) (fun r hr ↦ ?_) _ _ (by omega)
  simp only [only]
  by_cases h : r = K
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- **First inequality of Theorem 3.2:** `p(k, n + 1) ≤ p(k, n)` for `k ≤ n`. -/
theorem val_only_succ_le (K N : ℕ) :
    val (only K) (K + N + 2) 0 ≤ val (only K) (K + N + 1) 0 := by
  have h := val_diag_le N (K + N + 1)
  rw [val_only_symm K N]
  have e := val_only_symm K (N + 1)
  rw [show K + (N + 1) + 1 = K + N + 2 by ring] at e
  rw [e]
  exact h

/-- **The first inequality is not always strict:** `p(2, 3) = p(2, 4) = 1/3`. -/
theorem tie : val (only 1) 3 0 = 1 / 3 ∧ val (only 1) 4 0 = 1 / 3 := by
  constructor <;> norm_num [val, pay, only, sum_range_succ, max_def]

/-! ### Finitely many items -/

/-- At some relative rank it is right to go on. -/
lemma exists_pay_le_val (K N : ℕ) {d k : ℕ} (h : k + 1 + (d + 1) = K + N + 1) :
    ∃ r ∈ range (k + 1), pay (only K) (d + 1) (k + 1) r ≤ val (only K) (d + 1) (k + 1) := by
  by_contra hc
  push Not at hc
  have h1 := sum_pay K N (d + 1) (k + 1) (by omega)
  have h2 := one_div_le_val K N (d := d) (k := k + 1) (by omega)
  have h3 := sum_lt_sum_of_nonempty (s := range (k + 1)) ⟨0, by simp⟩ hc
  rw [h1, sum_const, card_range, nsmul_eq_mul] at h3
  have h4 : ((k + 1 : ℕ) : ℝ) * (1 / ((K : ℝ) + N + 1)) ≤
      ((k + 1 : ℕ) : ℝ) * val (only K) (d + 1) (k + 1) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [mul_one_div] at h4
  linarith

lemma gap_pos_step (K N : ℕ) {d k : ℕ} (h : k + 1 + (d + 1) = K + N + 2)
    (hg : 0 < gap (only K) (d + 1) (k + 1)) : 0 < gap (only K) (d + 1 + 1) k := by
  obtain ⟨r, hr, hle⟩ := exists_pay_le_val (K + 1) N (d := d) (k := k) (by omega)
  rw [← shift_only] at hle
  have h1 : 0 < ((k : ℝ) + 1) * gap (only K) (d + 1 + 1) k := by
    rw [gap_succ]
    exact hg.trans_le ((gap_le_term hle).trans
      (single_le_sum (f := term (only K) (d + 1) k) (fun i _ ↦ term_nonneg hg.le i) hr))
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h1

lemma gap_pos_zero (K N : ℕ) : ∀ k d, k + (d + 1) = K + N + 2 →
    0 < gap (only K) (d + 1) k → 0 < gap (only K) (K + N + 2) 0 := by
  intro k
  induction k with
  | zero => intro d h hg; rwa [show K + N + 2 = d + 1 by omega]
  | succ k ih => intro d h hg; exact ih (d + 1) (by omega) (gap_pos_step K N (by omega) hg)

lemma lt_of_gap_pos {K n : ℕ} (h : 0 < gap (only K) (n + 1) 0) :
    val (only (K + 1)) (n + 1) 0 < val (only K) n 0 := by
  rw [gap_start, shift_only] at h
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp h)

/-- The case `k ≥ 2` of `strict_diag`. -/
lemma strict_diag_of_pos (K N : ℕ) (hK : 1 ≤ K) (h : 2 * (K + N - 1) < N * (N - 1)) :
    val (only (K + 1)) (K + N + 2) 0 < val (only K) (K + N + 1) 0 := by
  obtain ⟨J, rfl⟩ : ∃ J, K = J + 1 := ⟨K - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := by
    rcases N with _ | _ | M
    · simp at h
    · simp at h
    · exact ⟨M, rfl⟩
  have h' : 2 * (J + M + 2) < (M + 2) * (M + 1) := by
    rwa [show J + 1 + (M + 2) - 1 = J + M + 2 by omega, show M + 2 - 1 = M + 1 by omega] at h
  apply lt_of_gap_pos
  refine gap_pos_zero (J + 1) (M + 2) (J + M + 2) 2 (by omega) ?_
  have hk : (0 : ℝ) < ((J + M + 2 : ℕ) : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (J : ℝ) + M + 4 := by positivity
  have hsum : 0 < (((J + M + 2 : ℕ) : ℝ) + 1) * gap (only (J + 1)) (2 + 1) (J + M + 2) := by
    rw [gap_succ]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := term (only (J + 1)) 2 (J + M + 2))
      (fun i _ ↦ term_nonneg (gap_nonneg _ _ _) i)
      (mem_range.mpr (show J + 1 + 1 < J + M + 2 + 1 by omega)))
    refine lt_of_lt_of_le ?_ (min_le_term (gap_nonneg _ _ _) (J + 1 + 1))
    refine lt_min ?_ ?_
    · have h1 : 1 / (((J + 1 : ℕ) : ℝ) + ((M + 2 : ℕ) : ℝ) + 1) ≤
          val (only (J + 1)) (2 - 1) (J + M + 2 + 1) :=
        one_div_le_val (J + 1) (M + 2) (d := 0) (k := J + M + 2 + 1) (by omega)
      have h2 : pay (only (J + 1)) (2 - 1) (J + M + 2 + 1) (J + 1 + 1) = 0 :=
        pay_only_of_lt _ _ _ (by omega)
      have h3 : (0 : ℝ) < 1 / (((J + 1 : ℕ) : ℝ) + ((M + 2 : ℕ) : ℝ) + 1) := by positivity
      rw [h2, sub_zero]
      exact mul_pos (by norm_num) (h3.trans_le h1)
    · refine mul_pos hk (sub_pos.mpr ?_)
      change val (only (J + 1)) 2 (J + M + 2) < pay (only (J + 1)) 2 (J + M + 2) (J + 1)
      have p1 : ∀ r, pay (only (J + 1)) 1 (J + M + 2 + 1) r =
          ((r + 1) * only (J + 1) (r + 1) + ((J : ℝ) + M + 3 - r) * only (J + 1) r) /
            (J + M + 4) := by
        intro r
        have e : pay (only (J + 1)) 1 (J + M + 2 + 1) r =
            ((r + 1) * only (J + 1) (r + 1) +
              (((J + M + 2 + 1 : ℕ) : ℝ) - r) * only (J + 1) r) /
              (((J + M + 2 + 1 : ℕ) : ℝ) + 1) := pay_succ _ 0 _ _
        rw [e]
        push_cast
        congr 1 <;> ring
      have v1 : val (only (J + 1)) 1 (J + M + 2 + 1) ≤ 1 / (J + M + 4) := by
        refine (val_le_div (J + 1) (M + 2) 1 (J + M + 2 + 1) (by omega)).trans (le_of_eq ?_)
        push_cast
        congr 1; ring
      have e2 : val (only (J + 1)) 2 (J + M + 2) * (((J + M + 2 : ℕ) : ℝ) + 1) =
          ∑ r ∈ range (J + M + 2 + 1), max (pay (only (J + 1)) 1 (J + M + 2 + 1) r)
            (val (only (J + 1)) 1 (J + M + 2 + 1)) := val_succ_mul _ 1 _
      have v2 : val (only (J + 1)) 2 (J + M + 2) * (((J + M + 2 : ℕ) : ℝ) + 1) ≤
          (2 * J + 2 * M + 4) / (J + M + 4) := by
        rw [e2]
        calc _ ≤ ∑ r ∈ range (J + M + 2 + 1), (1 / ((J : ℝ) + M + 4) +
                (if r = J + 1 then ((M : ℝ) + 1) / (J + M + 4) else 0) +
                (if r = J then (J : ℝ) / (J + M + 4) else 0)) := by
              have a1 : (0 : ℝ) ≤ ((M : ℝ) + 1) / (J + M + 4) := by positivity
              have a2 : (0 : ℝ) ≤ (J : ℝ) / (J + M + 4) := by positivity
              have a3 : (0 : ℝ) ≤ 1 / ((J : ℝ) + M + 4) := by positivity
              refine sum_le_sum fun r _ ↦ max_le ?_ (v1.trans ?_)
              · rw [p1 r]
                by_cases h1 : r = J + 1
                · subst h1
                  have o1 : only (J + 1) (J + 1 + 1) = 0 := by simp [only]
                  have o2 : only (J + 1) (J + 1) = 1 := by simp [only]
                  rw [o1, o2, ite_eq_left rfl, ite_eq_right (by omega), add_zero, ← add_div]
                  apply le_of_eq
                  push_cast
                  congr 1; ring
                · by_cases h2 : r = J
                  · subst h2
                    have o1 : only (r + 1) (r + 1) = 1 := by simp [only]
                    have o2 : only (r + 1) r = 0 := by simp [only]
                    rw [o1, o2, ite_eq_right h1, ite_eq_left rfl, add_zero, ← add_div]
                    apply le_of_eq
                    congr 1; ring
                  · have o1 : only (J + 1) (r + 1) = 0 := by simp [only, h2]
                    have o2 : only (J + 1) r = 0 := by simp [only, h1]
                    rw [o1, o2, ite_eq_right h1, ite_eq_right h2]
                    simpa using a3
              · split_ifs <;> linarith
          _ = _ := by
              rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, sum_ite_eq',
                sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)),
                ite_eq_left (mem_range.mpr (by omega)), nsmul_eq_mul]
              push_cast
              ring
      have p2 : pay (only (J + 1)) 2 (J + M + 2) (J + 1) * (((J + M + 2 : ℕ) : ℝ) + 1) =
          ((M : ℝ) + 1) * (M + 2) / (J + M + 4) := by
        have e : pay (only (J + 1)) 2 (J + M + 2) (J + 1) =
            ((((J + 1 : ℕ) : ℝ) + 1) * pay (only (J + 1)) 1 (J + M + 2 + 1) (J + 1 + 1) +
              (((J + M + 2 : ℕ) : ℝ) - ((J + 1 : ℕ) : ℝ)) *
                pay (only (J + 1)) 1 (J + M + 2 + 1) (J + 1)) /
              (((J + M + 2 : ℕ) : ℝ) + 1) := pay_succ _ 1 _ _
        have o1 : only (J + 1) (J + 1 + 1) = 0 := by simp [only]
        have o2 : only (J + 1) (J + 1) = 1 := by simp [only]
        rw [e, div_mul_cancel₀ _ hk.ne', pay_only_of_lt _ _ _ (Nat.lt_succ_self _), p1 (J + 1),
          o1, o2]
        push_cast
        ring
      refine lt_of_mul_lt_mul_right (lt_of_le_of_lt v2 ?_) hk.le
      rw [p2]
      have h'' : (2 : ℝ) * (J + M + 2) < (M + 2) * (M + 1) := by exact_mod_cast h'
      exact div_lt_div_of_pos_right (by linarith) hn
  exact (mul_pos_iff_of_pos_left hk).mp hsum

/-- The case `k = 1` of `strict_diag`: `p(2, n + 1) < p(1, n)` for `n = M + 3 ≥ 4`. -/
lemma strict_diag_zero (M : ℕ) (hM : 1 ≤ M) :
    val (only (0 + 1)) (0 + (M + 2) + 2) 0 < val (only 0) (0 + (M + 2) + 1) 0 := by
  apply lt_of_gap_pos
  refine gap_pos_zero 0 (M + 2) (M + 1) 2 (by omega) ?_
  have hk : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (M : ℝ) + 3 := by positivity
  have hsum : 0 < (((M + 1 : ℕ) : ℝ) + 1) * gap (only 0) (2 + 1) (M + 1) := by
    rw [gap_succ]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := term (only 0) 2 (M + 1))
      (fun i _ ↦ term_nonneg (gap_nonneg _ _ _) i)
      (mem_range.mpr (show 0 + 1 < M + 1 + 1 by omega)))
    refine lt_of_lt_of_le ?_ (min_le_term (gap_nonneg _ _ _) (0 + 1))
    refine lt_min ?_ ?_
    · have h1 : 1 / (((0 : ℕ) : ℝ) + ((M + 2 : ℕ) : ℝ) + 1) ≤
          val (only 0) (2 - 1) (M + 1 + 1) :=
        one_div_le_val 0 (M + 2) (d := 0) (k := M + 1 + 1) (by omega)
      have h2 : pay (only 0) (2 - 1) (M + 1 + 1) (0 + 1) = 0 :=
        pay_only_of_lt _ _ _ (by omega)
      have h3 : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + ((M + 2 : ℕ) : ℝ) + 1) := by positivity
      rw [h2, sub_zero]
      exact mul_pos (by norm_num) (h3.trans_le h1)
    · refine mul_pos hk (sub_pos.mpr ?_)
      change val (only 0) 2 (M + 1) < pay (only 0) 2 (M + 1) 0
      have o1 : only 0 (0 + 1) = 0 := by simp [only]
      have o2 : only 0 0 = 1 := by simp [only]
      have p1 : ∀ r, pay (only 0) 1 (M + 1 + 1) r =
          ((r + 1) * only 0 (r + 1) + ((M : ℝ) + 2 - r) * only 0 r) / (M + 3) := by
        intro r
        have e : pay (only 0) 1 (M + 1 + 1) r =
            ((r + 1) * only 0 (r + 1) + (((M + 1 + 1 : ℕ) : ℝ) - r) * only 0 r) /
              (((M + 1 + 1 : ℕ) : ℝ) + 1) := pay_succ _ 0 _ _
        rw [e]
        push_cast
        congr 1 <;> ring
      have v1 : val (only 0) 1 (M + 1 + 1) ≤ 1 / (M + 3) := by
        refine (val_le_div 0 (M + 2) 1 (M + 1 + 1) (by omega)).trans (le_of_eq ?_)
        push_cast
        congr 1; ring
      have e2 : val (only 0) 2 (M + 1) * (((M + 1 : ℕ) : ℝ) + 1) =
          ∑ r ∈ range (M + 1 + 1), max (pay (only 0) 1 (M + 1 + 1) r)
            (val (only 0) 1 (M + 1 + 1)) := val_succ_mul _ 1 _
      have v2 : val (only 0) 2 (M + 1) * (((M + 1 : ℕ) : ℝ) + 1) ≤ (2 * M + 3) / (M + 3) := by
        rw [e2]
        calc _ ≤ ∑ r ∈ range (M + 1 + 1), (1 / ((M : ℝ) + 3) +
                (if r = 0 then ((M : ℝ) + 1) / (M + 3) else 0)) := by
              have a1 : (0 : ℝ) ≤ ((M : ℝ) + 1) / (M + 3) := by positivity
              have a2 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 3) := by positivity
              refine sum_le_sum fun r _ ↦ max_le ?_ (v1.trans ?_)
              · rw [p1 r]
                by_cases h1 : r = 0
                · subst h1
                  rw [o1, o2, ite_eq_left rfl, ← add_div]
                  apply le_of_eq
                  push_cast
                  congr 1; ring
                · have o3 : only 0 (r + 1) = 0 := by simp [only]
                  have o4 : only 0 r = 0 := by simp [only, h1]
                  rw [o3, o4, ite_eq_right h1]
                  simpa using a2
              · split_ifs <;> linarith
          _ = _ := by
              rw [sum_add_distrib, sum_const, card_range, sum_ite_eq',
                ite_eq_left (mem_range.mpr (by omega)), nsmul_eq_mul]
              push_cast
              ring
      have p2 : pay (only 0) 2 (M + 1) 0 * (((M + 1 : ℕ) : ℝ) + 1) =
          ((M : ℝ) + 1) * (M + 2) / (M + 3) := by
        have e : pay (only 0) 2 (M + 1) 0 =
            ((((0 : ℕ) : ℝ) + 1) * pay (only 0) 1 (M + 1 + 1) (0 + 1) +
              (((M + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * pay (only 0) 1 (M + 1 + 1) 0) /
              (((M + 1 : ℕ) : ℝ) + 1) := pay_succ _ 1 _ _
        rw [e, div_mul_cancel₀ _ hk.ne',
          pay_only_of_lt (K := 0) 1 (M + 1 + 1) (0 + 1) (by omega), p1 0, o1, o2]
        push_cast
        ring
      refine lt_of_mul_lt_mul_right (lt_of_le_of_lt v2 ?_) hk.le
      rw [p2]
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      exact div_lt_div_of_pos_right (by nlinarith [mul_self_nonneg ((M : ℝ) - 1)]) hn
  exact (mul_pos_iff_of_pos_left hk).mp hsum

/-- `p(k + 1, n + 1) < p(k, n)` for `k = K + 1` and `N = n - k` if `N (N - 1) > 2 (n - 2)`. -/
theorem strict_diag (K N : ℕ) (h : 2 * (K + N - 1) < N * (N - 1)) :
    val (only (K + 1)) (K + N + 2) 0 < val (only K) (K + N + 1) 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have hN : 3 ≤ N := by
      by_contra hc
      obtain rfl | rfl | rfl : N = 0 ∨ N = 1 ∨ N = 2 := by omega
      all_goals omega
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    exact strict_diag_zero M (by omega)
  · exact strict_diag_of_pos K N hK h

/-- `p(k, n + 1) < p(k, n)` for `k = K + 1` and `N = n - k` if `K (K - 1) > 2 (n - 2)`. -/
theorem strict_item (K N : ℕ) (h : 2 * (N + K - 1) < K * (K - 1)) :
    val (only K) (K + N + 2) 0 < val (only K) (K + N + 1) 0 := by
  have h1 := strict_diag N K h
  have e := val_only_symm K (N + 1)
  rw [show K + (N + 1) + 1 = K + N + 2 by ring] at e
  rw [e, val_only_symm K N, show K + N + 2 = N + K + 2 by ring, show K + N + 1 = N + K + 1 by ring]
  exact h1

/-! ### The last few items -/

lemma le_pay_late (K : ℕ) {n : ℕ} : ∀ d m, m + d = n → 2 * d ≤ n → K ≤ m →
    1 - 2 * ((K : ℝ) + 1) * d / n ≤ pay (only K) d m K := by
  intro d
  induction d with
  | zero => intro m _ _ _; simp [pay, only]
  | succ d ih =>
    intro m hm hd hK
    have h1 := ih (m + 1) (by omega) (by omega) (by omega)
    have h2 := (pay_mem (only_nonneg K) (only_le_one K) d (m + 1) K (by omega)).2
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have e : pay (only K) (d + 1) m K = pay (only K) d (m + 1) K -
        ((K : ℝ) + 1) / (m + 1) * pay (only K) d (m + 1) K := by
      have h0 : ((K : ℝ) + 1) / (m + 1) * (m + 1) = K + 1 := div_mul_cancel₀ _ hm1.ne'
      rw [pay_succ, pay_only_of_lt d (m + 1) (K + 1) (Nat.lt_succ_self K), div_eq_iff hm1.ne']
      linear_combination pay (only K) d (m + 1) K * h0
    have h3 : ((K : ℝ) + 1) / (m + 1) ≤ 2 * ((K : ℝ) + 1) / n := by
      rw [div_le_div_iff₀ hm1 hn]
      have h4 : (n : ℝ) ≤ 2 * (m + 1) := by exact_mod_cast (show n ≤ 2 * (m + 1) by omega)
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity)
      linarith
    have h4 : ((K : ℝ) + 1) / (m + 1) * pay (only K) d (m + 1) K ≤ ((K : ℝ) + 1) / (m + 1) * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : 2 * ((K : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) / n =
        2 * ((K : ℝ) + 1) * d / n + 2 * ((K : ℝ) + 1) / n := by
      push_cast; ring
    rw [e, h5]
    linarith

/-- Near the end, an item that is now at the target rank beats going on by at least `1/2`. -/
lemma half_le (K N : ℕ) {d m : ℕ} (hd : (4 * K + 6) * d ≤ K + N + 1) (h : m + d = K + N + 1) :
    val (only K) d m + 1 / 2 ≤ pay (only K) d m K := by
  have hKd : K + d ≤ K + N + 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · omega
    · have := Nat.mul_le_mul_left K h0
      nlinarith
  have h1 := le_pay_late K d m h (by nlinarith [Nat.zero_le (K * d)]) (by omega)
  have h2 := val_le_div K N d m h
  have hn : (0 : ℝ) < (K : ℝ) + N + 1 := by positivity
  have h3 : ((4 : ℝ) * K + 6) * d ≤ K + N + 1 := by exact_mod_cast hd
  have h4 : 2 * ((K : ℝ) + 1) * d / (K + N + 1) + d / (K + N + 1) ≤ 1 / 2 := by
    rw [← add_div, div_le_div_iff₀ hn two_pos]
    linarith
  push_cast at h1
  linarith

lemma le_val_late (K N : ℕ) {D : ℕ} (hD : (4 * K + 6) * D ≤ K + N + 1) :
    ∀ d, d ≤ D + 1 → ∀ k, k + d = K + N + 1 →
      (d : ℝ) / (2 * (K + N + 1)) ≤ val (only K) d k := by
  intro d
  induction d with
  | zero => intro _ k _; simp [val]
  | succ d ih =>
    intro hd k hk
    have h0 : (4 * K + 6) * d ≤ K + N + 1 := (Nat.mul_le_mul_left _ (by omega)).trans hD
    have h1 := ih (by omega) (k + 1) (by omega)
    have h2 := half_le K N (d := d) (m := k + 1) h0 (by omega)
    have hKk : K < k + 1 := by
      rcases Nat.eq_zero_or_pos d with rfl | h3
      · omega
      · have := Nat.mul_le_mul_left K h3
        nlinarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hn : (0 : ℝ) < (K : ℝ) + N + 1 := by positivity
    have hkn : (k : ℝ) + 1 ≤ K + N + 1 := by exact_mod_cast (show k + 1 ≤ K + N + 1 by omega)
    have h3 : ((k : ℝ) + 1) * val (only K) d (k + 1) + 1 / 2 ≤
        val (only K) (d + 1) k * (k + 1) := by
      rw [val_succ_mul]
      calc ((k : ℝ) + 1) * val (only K) d (k + 1) + 1 / 2 =
            ∑ r ∈ range (k + 1), (val (only K) d (k + 1) + if r = K then 1 / 2 else 0) := by
            rw [sum_add_distrib, sum_const, card_range, sum_ite_eq',
              ite_eq_left (mem_range.mpr hKk), nsmul_eq_mul]
            push_cast; ring
        _ ≤ _ := by
            refine sum_le_sum fun r _ ↦ ?_
            split_ifs with h
            · subst h; exact h2.trans (le_max_left _ _)
            · rw [add_zero]; exact le_max_right _ _
    have h4 : val (only K) d (k + 1) + 1 / (2 * ((k : ℝ) + 1)) ≤ val (only K) (d + 1) k := by
      have e : 1 / (2 * ((k : ℝ) + 1)) * (k + 1) = 1 / 2 := by field_simp
      refine le_of_mul_le_mul_right ?_ hk1
      rw [add_mul, e]
      linarith
    have h5 : 1 / (2 * ((K : ℝ) + N + 1)) ≤ 1 / (2 * ((k : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h6 : ((d + 1 : ℕ) : ℝ) / (2 * (K + N + 1)) =
        d / (2 * (K + N + 1)) + 1 / (2 * (K + N + 1)) := by
      push_cast; ring
    rw [h6]
    linarith

/-! ### How the gap travels back to the first item -/

/-- One step back: relative ranks above `K + 1` pass the gap on, and rank `K + 1` adds to it. -/
lemma gap_step (K d j : ℕ) :
    (j : ℝ) * gap (only K) d (K + 1 + j + 1) + term (only K) d (K + 1 + j) (K + 1) ≤
      (((K + 1 + j : ℕ) : ℝ) + 1) * gap (only K) (d + 1) (K + 1 + j) := by
  have hg := gap_nonneg (only K) d (K + 1 + j + 1)
  have e : range (K + 1 + j + 1) = range (K + 1 + 1 + j) := by congr 1; ring
  rw [gap_succ, e, sum_range_add, sum_range_succ]
  have h1 : 0 ≤ ∑ r ∈ range (K + 1), term (only K) d (K + 1 + j) r :=
    sum_nonneg fun r _ ↦ term_nonneg hg r
  have h2 : ∑ _x ∈ range j, gap (only K) d (K + 1 + j + 1) ≤
      ∑ x ∈ range j, term (only K) d (K + 1 + j) (K + 1 + 1 + x) := by
    refine sum_le_sum fun x _ ↦ gap_le_term ?_
    rw [shift_only, pay_only_of_lt _ _ _ (by omega)]
    exact val_nonneg _ _ _
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  linarith

/-- The rising product `j (j + 1) ⋯ (j + c - 1)`. -/
noncomputable def w (c j : ℕ) : ℝ := ∏ i ∈ range c, ((j : ℝ) + i)

lemma w_nonneg (c j : ℕ) : 0 ≤ w c j := prod_nonneg fun i _ ↦ by positivity

lemma w_succ (c j : ℕ) : (j : ℝ) * w c (j + 1) = (j + c) * w c j := by
  have h1 := prod_range_succ (fun i : ℕ ↦ (j : ℝ) + i) c
  have h2 := prod_range_succ' (fun i : ℕ ↦ (j : ℝ) + i) c
  have h3 : ∏ i ∈ range c, ((j : ℝ) + ((i + 1 : ℕ) : ℝ)) = w c (j + 1) := by
    refine prod_congr rfl fun i _ ↦ ?_
    push_cast; ring
  have h : w c j * ((j : ℝ) + c) = w c (j + 1) * ((j : ℝ) + ((0 : ℕ) : ℝ)) := by
    rw [← h3]
    exact h1.symm.trans h2
  rw [Nat.cast_zero, add_zero] at h
  linear_combination -h

lemma pow_le_w (c j : ℕ) : (j : ℝ) ^ c ≤ w c j := by
  calc (j : ℝ) ^ c = ∏ _i ∈ range c, (j : ℝ) := by rw [prod_const, card_range]
    _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

lemma w_le_pow {c j n : ℕ} (h : j + c ≤ n + 1) : w c j ≤ (n : ℝ) ^ c := by
  calc w c j ≤ ∏ _i ∈ range c, (n : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ by
          have := mem_range.mp hi
          exact_mod_cast (show j + i ≤ n by omega)
    _ = _ := by rw [prod_const, card_range]

/-- What the last `d` decisions contribute. -/
lemma gap_late (K N : ℕ) {D : ℕ} (hD : (4 * K + 6) * D ≤ K + N + 1) :
    ∀ d, d ≤ D → ∀ j, K + 1 + j + (d + 1) = K + N + 2 →
      w (K + 2) j * (((d : ℝ) + 1) * d * (d - 1) / (6 * ((K : ℝ) + N + 1) ^ (K + 4))) ≤
        gap (only K) (d + 1) (K + 1 + j) := by
  intro d
  induction d with
  | zero =>
    intro _ j _
    have := gap_nonneg (only K) (0 + 1) (K + 1 + j)
    simpa using this
  | succ d ih =>
    intro hd j hj
    have h1 : w (K + 2) (j + 1) *
        (((d : ℝ) + 1) * d * (d - 1) / (6 * ((K : ℝ) + N + 1) ^ (K + 4))) ≤
          gap (only K) (d + 1) (K + 1 + j + 1) := ih (by omega) (j + 1) (by omega)
    have h2 := gap_step K (d + 1) j
    have hn : (0 : ℝ) < (K : ℝ) + N + 1 := by positivity
    have hd' : (4 * K + 6) * (d + 1) ≤ K + N + 1 := (Nat.mul_le_mul_left _ hd).trans hD
    have h6d : 6 * (d + 1) ≤ K + N + 1 := by nlinarith [Nat.zero_le (K * (d + 1))]
    have h3 : ((d : ℝ) + 1) * d / (2 * (K + N + 1)) ≤
        term (only K) (d + 1) (K + 1 + j) (K + 1) := by
      refine le_trans (le_min ?_ ?_) (min_le_term (gap_nonneg _ _ _) (K + 1))
      · rw [Nat.add_sub_cancel, pay_only_of_lt _ _ _ (Nat.lt_succ_self K), sub_zero]
        have h4 := le_val_late K N hD d (by omega) (K + 1 + j + 1) (by omega)
        calc ((d : ℝ) + 1) * d / (2 * (K + N + 1)) =
              ((d + 1 : ℕ) : ℝ) * (d / (2 * (K + N + 1))) := by push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
      · have h5 := half_le K N (d := d + 1) (m := K + 1 + j) hd' (by omega)
        change _ ≤ (((K + 1 + j : ℕ) : ℝ) + 1) *
          (pay (only K) (d + 1) (K + 1 + j) K - val (only K) (d + 1) (K + 1 + j))
        have h6 : ((d : ℝ) + 1) * d / (2 * (K + N + 1)) ≤
            (((K + 1 + j : ℕ) : ℝ) + 1) * (1 / 2) := by
          have a1 : (d : ℝ) ≤ K + N + 1 := by exact_mod_cast (show d ≤ K + N + 1 by omega)
          have a2 : (d : ℝ) + 1 ≤ ((K + 1 + j : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show d + 1 ≤ K + 1 + j + 1 by omega)
          rw [div_le_iff₀ (by positivity)]
          have a3 := mul_le_mul a2 a1 (Nat.cast_nonneg d)
            (by positivity : (0 : ℝ) ≤ ((K + 1 + j : ℕ) : ℝ) + 1)
          linarith
        exact h6.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    set k1 : ℝ := ((K + 1 + j : ℕ) : ℝ) + 1 with hk1
    set n' : ℝ := (K : ℝ) + N + 1 with hn'
    have hk1pos : 0 < k1 := by positivity
    have hk1n : k1 ≤ n' := by
      rw [hk1, hn']; exact_mod_cast (show K + 1 + j + 1 ≤ K + N + 1 by omega)
    have hw : w (K + 2) j ≤ n' ^ (K + 2) := by
      have := w_le_pow (c := K + 2) (j := j) (n := K + N + 1) (by omega)
      push_cast at this
      exact this
    have h7 : k1 * w (K + 2) j ≤ n' ^ (K + 3) := by
      calc _ ≤ n' * n' ^ (K + 2) := mul_le_mul hk1n hw (w_nonneg _ _) hn.le
        _ = _ := by ring
    have h8 : ((d : ℝ) + 1) * d / (2 * n' ^ (K + 4)) * (k1 * w (K + 2) j) ≤
        ((d : ℝ) + 1) * d / (2 * n') := by
      calc _ ≤ ((d : ℝ) + 1) * d / (2 * n' ^ (K + 4)) * n' ^ (K + 3) :=
            mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by
            rw [show n' ^ (K + 4) = n' ^ (K + 3) * n' by ring]
            field_simp
    have h9 : (j : ℝ) * w (K + 2) (j + 1) = k1 * w (K + 2) j := by
      rw [w_succ, hk1]; push_cast; ring
    have h10 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    refine le_of_mul_le_mul_left ?_ hk1pos
    calc k1 * (w (K + 2) j * ((((d + 1 : ℕ) : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) *
            (((d + 1 : ℕ) : ℝ) - 1) / (6 * n' ^ (K + 4))))
        = (j : ℝ) * w (K + 2) (j + 1) * (((d : ℝ) + 1) * d * (d - 1) / (6 * n' ^ (K + 4))) +
            ((d : ℝ) + 1) * d / (2 * n' ^ (K + 4)) * (k1 * w (K + 2) j) := by
          rw [h9]; push_cast; ring_nf
      _ ≤ _ := by
          rw [mul_assoc]
          exact (add_le_add h10 (h8.trans h3)).trans h2

lemma gap_middle (K : ℕ) {σ : ℝ} : ∀ i j d,
    w (K + 2) (j + i) * σ ≤ gap (only K) d (K + 1 + (j + i)) →
      w (K + 2) j * σ ≤ gap (only K) (d + i) (K + 1 + j) := by
  intro i
  induction i with
  | zero => intro j d h; exact h
  | succ i ih =>
    intro j d h
    have h' : w (K + 2) (j + i + 1) * σ ≤ gap (only K) d (K + 1 + (j + i) + 1) := h
    have h1 : w (K + 2) (j + i) * σ ≤ gap (only K) (d + 1) (K + 1 + (j + i)) := by
      have h2 := gap_step K d (j + i)
      have h3 : 0 ≤ term (only K) d (K + 1 + (j + i)) (K + 1) :=
        term_nonneg (gap_nonneg _ _ _) _
      have h4 := w_succ (K + 2) (j + i)
      have h5 := mul_le_mul_of_nonneg_left h'
        (Nat.cast_nonneg (j + i) : (0 : ℝ) ≤ ((j + i : ℕ) : ℝ))
      refine le_of_mul_le_mul_left ?_
        (show (0 : ℝ) < ((K + 1 + (j + i) : ℕ) : ℝ) + 1 by positivity)
      calc (((K + 1 + (j + i) : ℕ) : ℝ) + 1) * (w (K + 2) (j + i) * σ)
          = ((j + i : ℕ) : ℝ) * w (K + 2) (j + i + 1) * σ := by
            rw [h4]; push_cast; ring
        _ ≤ _ := by rw [mul_assoc]; linarith
    have h6 := ih j (d + 1) h1
    rwa [show d + 1 + i = d + (i + 1) by ring] at h6

/-- Early on no item is worth taking, and the gap is passed on in full. -/
lemma gap_early (K N : ℕ) {D : ℕ} (hD : (4 * (K + 1) + 6) * D ≤ K + 1 + N + 1) :
    ∀ k d, 2 * k ≤ D → k + d = K + N + 2 →
      gap (only K) d k ≤ gap (only K) (K + N + 2) 0 := by
  have hD' : 10 * D ≤ K + N + 2 := by nlinarith [Nat.zero_le (K * D)]
  intro k
  induction k with
  | zero => intro d _ h; rw [show K + N + 2 = d by omega]
  | succ k ih =>
    intro d hk h
    refine le_trans ?_ (ih (d + 1) (by omega) (by omega))
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    rw [gap_succ]
    calc ((k : ℝ) + 1) * gap (only K) d (k + 1) =
          ∑ _r ∈ range (k + 1), gap (only K) d (k + 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          refine sum_le_sum fun r hr ↦ gap_le_term ?_
          rw [shift_only]
          have h1 := sum_pay (K + 1) N d (k + 1) (by omega)
          have h2 : pay (only (K + 1)) d (k + 1) r ≤
              ∑ i ∈ range (k + 1), pay (only (K + 1)) d (k + 1) i :=
            single_le_sum (f := fun i ↦ pay (only (K + 1)) d (k + 1) i)
              (fun i hi ↦ (pay_mem (only_nonneg _) (only_le_one _) d (k + 1) i
                (mem_range.mp hi).le).1) hr
          have h3 := le_val_late (K + 1) N hD D (by omega) (K + N + 2 - D) (by omega)
          have h4 : val (only (K + 1)) D (K + N + 2 - D) ≤ val (only (K + 1)) d (k + 1) := by
            have := val_mono (only (K + 1)) D (K + N + 2 - D - (k + 1)) (k + 1)
            rwa [show k + 1 + (K + N + 2 - D - (k + 1)) = K + N + 2 - D by omega,
              show D + (K + N + 2 - D - (k + 1)) = d by omega] at this
          rw [h1] at h2
          refine h2.trans (le_trans ?_ (h3.trans h4))
          have hX : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) + N + 1 := by positivity
          have h5 : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast hk
          rw [div_le_div_iff₀ hX (by positivity)]
          have h6 := mul_le_mul_of_nonneg_right h5 hX.le
          linarith

/-- **An explicit gap.** For the sizes `n = (16 K + 40) M` with `M > K`, the chance drops by at
least a constant that does not depend on `M`. -/
theorem explicit_gap (K M N : ℕ) (hM : K + 1 ≤ M) (hN : K + N + 1 = (16 * K + 40) * M) :
    5 / (16 * (K : ℝ) + 40) ^ (K + 5) ≤
      val (only K) (K + N + 1) 0 - val (only (K + 1)) (K + N + 2) 0 := by
  have hD1 : (4 * K + 6) * (4 * M) ≤ K + N + 1 := by rw [hN]; nlinarith
  have hD2 : (4 * (K + 1) + 6) * (4 * M) ≤ K + 1 + N + 1 := by
    have : (4 * (K + 1) + 6) * (4 * M) = (16 * K + 40) * M := by ring
    omega
  have h24 : 24 * M ≤ K + N + 1 := by nlinarith [Nat.zero_le (K * M)]
  obtain ⟨i, hi⟩ : ∃ i, N = 4 * M + (M + i) := ⟨N - 5 * M, by omega⟩
  have h1 := gap_late K N hD1 (4 * M) le_rfl (M + i) (by omega)
  have h2 := gap_middle K i M (4 * M + 1) h1
  have h3 := h2.trans (gap_early K N hD2 (K + 1 + M) (4 * M + 1 + i) (by omega) (by omega))
  rw [show K + N + 2 = K + N + 1 + 1 by ring, gap_start, shift_only] at h3
  have hx := val_diag_le K (K + N + 1)
  rw [show K + N + 2 = K + N + 1 + 1 by ring]
  set x := val (only K) (K + N + 1) 0 - val (only (K + 1)) (K + N + 1 + 1) 0 with hxdef
  have hx0 : 0 ≤ x := sub_nonneg.mpr hx
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hMpos : (0 : ℝ) < M := by linarith
  set C : ℝ := 16 * (K : ℝ) + 40 with hC
  have hC0 : (40 : ℝ) ≤ C := by rw [hC]; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hCpos : 0 < C := by linarith
  have hn : (K : ℝ) + N + 1 = C * M := by
    have : ((K + N + 1 : ℕ) : ℝ) = (((16 * K + 40) * M : ℕ) : ℝ) := by rw [hN]
    push_cast at this
    rw [hC]; exact this
  have hn2 : ((K + N + 1 : ℕ) : ℝ) = C * M := by rw [← hn]; push_cast; ring
  rw [hn, hn2] at h3
  have hs : 10 * (M : ℝ) ^ 3 / (C * M) ^ (K + 4) ≤
      (((4 * M : ℕ) : ℝ) + 1) * ((4 * M : ℕ) : ℝ) * (((4 * M : ℕ) : ℝ) - 1) /
        (6 * (C * M) ^ (K + 4)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 10 * (M : ℝ) ^ 3 * 6 ≤
        (((4 * M : ℕ) : ℝ) + 1) * ((4 * M : ℕ) : ℝ) * (((4 * M : ℕ) : ℝ) - 1) := by
      push_cast
      nlinarith [mul_nonneg hMpos.le (sub_nonneg.mpr (one_le_pow₀ hM0 : (1 : ℝ) ≤ (M : ℝ) ^ 2))]
    have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ (C * M) ^ (K + 4))
    linarith
  have h4 : (M : ℝ) ^ (K + 2) * (10 * (M : ℝ) ^ 3 / (C * M) ^ (K + 4)) ≤ (C * M + 1) * x :=
    (mul_le_mul (pow_le_w _ _) hs (by positivity) (w_nonneg _ _)).trans h3
  have h5 : (C * M + 1) * x ≤ 2 * (C * M) * x := by
    refine mul_le_mul_of_nonneg_right ?_ hx0
    nlinarith
  have e1 : (M : ℝ) ^ (K + 2) * (10 * (M : ℝ) ^ 3 / (C * M) ^ (K + 4)) =
      5 / C ^ (K + 5) * (2 * (C * M)) := by
    rw [mul_pow, show C ^ (K + 5) = C ^ (K + 4) * C by ring,
      show (M : ℝ) ^ (K + 4) = M ^ (K + 2) * M ^ 2 by ring]
    field_simp
    ring
  rw [e1] at h4
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * (C * M) by positivity)
  linarith

/-! ### The limit of many items -/

/-- `p(K + 1, ∞)`: the limit of the best chance as the number of items grows. -/
noncomputable def limVal (K : ℕ) : ℝ := ⨅ N : ℕ, val (only K) (K + N + 1) 0

lemma antitone_val (K : ℕ) : Antitone fun N : ℕ ↦ val (only K) (K + N + 1) 0 :=
  antitone_nat_of_succ_le fun N ↦ val_only_succ_le K N

lemma bddBelow_val (K : ℕ) : BddBelow (Set.range fun N : ℕ ↦ val (only K) (K + N + 1) 0) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact val_nonneg _ _ _⟩

theorem tendsto_limVal (K : ℕ) : Filter.Tendsto (fun N : ℕ ↦ val (only K) (K + N + 1) 0)
    Filter.atTop (nhds (limVal K)) :=
  tendsto_atTop_ciInf (antitone_val K) (bddBelow_val K)

/-- **Third inequality of Theorem 3.2, strict:** `p(k + 1, ∞) < p(k, ∞)` for every `k`. -/
theorem limVal_strictAnti : StrictAnti limVal := by
  refine strictAnti_nat_of_succ_lt fun K ↦ ?_
  have hC : (0 : ℝ) < 5 / (16 * (K : ℝ) + 40) ^ (K + 5) := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_lt_of_ciInf_lt
    (show (⨅ N : ℕ, val (only K) (K + N + 1) 0) <
      limVal K + 5 / (16 * (K : ℝ) + 40) ^ (K + 5) from lt_add_of_pos_right _ hC)
  have hbig : K + N₀ + 1 ≤ (16 * K + 40) * (K + N₀ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨N, hN⟩ : ∃ N, K + N + 1 = (16 * K + 40) * (K + N₀ + 1) :=
    ⟨(16 * K + 40) * (K + N₀ + 1) - K - 1, by omega⟩
  have h1 := explicit_gap K (K + N₀ + 1) N (by omega) hN
  have h2 : val (only K) (K + N + 1) 0 ≤ val (only K) (K + N₀ + 1) 0 :=
    antitone_val K (show N₀ ≤ N by omega)
  have h3 : limVal (K + 1) ≤ val (only (K + 1)) (K + 1 + N + 1) 0 :=
    ciInf_le (bddBelow_val (K + 1)) N
  rw [show K + 1 + N + 1 = K + N + 2 by ring] at h3
  linarith

/-! ### Statements about stopping rules -/

/-- Started at position `k`, the rule first stops at the item that has exactly `r₀` better
ones. -/
def PicksFrom (r₀ : ℕ) (S : Rule) (k : ℕ) {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ j, k ≤ j ∧ (∃ h : j < n, (σ ⟨j, h⟩ : ℕ) = r₀) ∧ S j n σ ∧ ∀ i, k ≤ i → i < j → ¬ S i n σ

lemma E_reward_only (r₀ : ℕ) (S : Rule) (n : ℕ) :
    E n (fun σ ↦ reward (only r₀) S σ n 0) = prob n (fun σ ↦ PicksFrom r₀ S 0 σ) := by
  classical
  rw [← E_ite]
  exact E_congr fun σ ↦ reward_indicator r₀ S σ n 0 (Nat.zero_add n)

/-- `p(k, n)` for `k ≥ 1`: the best chance of stopping at the `k`-th best of `n` items, where
`k = 1` is the best one. See `bestProb_isGreatest`. -/
noncomputable def bestProb (k n : ℕ) : ℝ := val (only (k - 1)) n 0

/-- `bestProb k n` is the largest chance over all rules that decide from the relative ranks seen
so far, and some rule reaches it. -/
theorem bestProb_isGreatest (k n : ℕ) :
    IsGreatest {x | ∃ S : Rule, Adapted S ∧ x = prob n (fun σ ↦ PicksFrom (k - 1) S 0 σ)}
      (bestProb k n) := by
  obtain ⟨h1, h2⟩ := rank_optimal (only (k - 1)) n
  refine ⟨⟨optRule (only (k - 1)) n, adapted_optRule _ n, ?_⟩, ?_⟩
  · rw [← E_reward_only]; exact h1.symm
  · rintro x ⟨S, hS, rfl⟩
    rw [← E_reward_only]; exact h2 S hS

/-- `p(k, n + 1) ≤ p(k, n)`. -/
theorem bestProb_succ_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    bestProb k (n + 1) ≤ bestProb k n := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  exact val_only_succ_le K N

/-- `p(k + 1, n + 1) ≤ p(k, n)`. -/
theorem bestProb_diag_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    bestProb (k + 1) (n + 1) ≤ bestProb k n := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact val_diag_le K n

/-- **Neither inequality is always strict:** `p(2, 3) = p(2, 4) = p(3, 4) = 1/3`. -/
theorem not_always_strict :
    bestProb 2 3 = 1 / 3 ∧ bestProb 2 4 = 1 / 3 ∧ bestProb 3 4 = 1 / 3 :=
  ⟨tie.1, tie.2, (val_only_symm 2 1).trans tie.2⟩

/-- **A whole family of ties:** `p(2, n) = p(2, n + 1)` for every odd `n ≥ 3`. -/
theorem bestProb_two_tie {m : ℕ} (hm : 1 ≤ m) :
    bestProb 2 (2 * m + 1) = bestProb 2 (2 * m + 2) := by
  have h1 := val_second (n := 2 * m + 1) (by omega)
  have h2 := val_second (n := 2 * m + 2) (by omega)
  rw [show (2 * m + 1) / 2 = m by omega] at h1
  rw [show (2 * m + 2) / 2 = m + 1 by omega] at h2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  change val (fun r ↦ if r = 1 then 1 else 0) (2 * m + 1) 0 =
    val (fun r ↦ if r = 1 then 1 else 0) (2 * m + 2) 0
  rw [h1, h2, div_eq_div_iff]
  · push_cast; ring
  · push_cast; exact (mul_pos (by linarith) (by linarith)).ne'
  · push_cast; exact (mul_pos (by linarith) (by linarith)).ne'

/-- `p(k, n + 1) < p(k, n)` for `1 ≤ k ≤ n` if `(k - 1) (k - 2) > 2 (n - 2)`. -/
theorem bestProb_succ_lt {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : 2 * (n - 2) < (k - 1) * (k - 2)) : bestProb k (n + 1) < bestProb k n := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  rw [show K + N + 1 - 2 = N + K - 1 by omega, show K + 1 - 1 = K by omega,
    show K + 1 - 2 = K - 1 by omega] at h
  exact strict_item K N h

/-- `p(k + 1, n + 1) < p(k, n)` for `1 ≤ k ≤ n` if `(n - k) (n - k - 1) > 2 (n - 2)`. -/
theorem bestProb_diag_lt {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : 2 * (n - 2) < (n - k) * (n - k - 1)) : bestProb (k + 1) (n + 1) < bestProb k n := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + N + 1 := ⟨n - K - 1, by omega⟩
  rw [show K + N + 1 - 2 = K + N - 1 by omega, show K + N + 1 - (K + 1) = N by omega] at h
  exact strict_diag K N h

/-- `p(k, ∞)`, the limit of `p(k, n)` as `n → ∞`. See `tendsto_bestProb`. -/
noncomputable def bestProbInf (k : ℕ) : ℝ := limVal (k - 1)

/-- `p(k, n)` tends to `p(k, ∞)` as `n → ∞`. -/
theorem tendsto_bestProb {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (bestProb k) Filter.atTop (nhds (bestProbInf k)) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  refine (Filter.tendsto_add_atTop_iff_nat (K + 1)).mp ((tendsto_limVal K).congr fun N ↦ ?_)
  rw [show N + (K + 1) = K + N + 1 by ring]
  rfl

/-- **The limits are strictly decreasing:** `p(k + 1, ∞) < p(k, ∞)` for every `k ≥ 1`. -/
theorem bestProbInf_succ_lt {k : ℕ} (hk : 1 ≤ k) : bestProbInf (k + 1) < bestProbInf k := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact limVal_strictAnti (Nat.lt_succ_self K)

end Secretary.ExactRank
