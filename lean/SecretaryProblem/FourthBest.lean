/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.TieCriterion

/-!
# Picking the fourth best item: ties are integer points on a cubic curve

Let `p(k, n)` be the best chance of stopping exactly at the `k`-th best of `n` items. `Ties.lean`
finds all `n` with `p(k, n + 1) = p(k, n)` for `k ≤ 3`. This file treats `k = 4`.

* `bestProb_four_lt`: `p(4, n + 1) < p(4, n)` for every `n ≥ 4` such that `3` does not divide
  `n + 1`.
* `bestProb_four_tie`: if `p(4, n + 1) = p(4, n)`, then `n + 1 = 3 c`, and the cubic equation
  `8 a³ - 27 a² c + 36 c³ - 12 a² + 81 a c - 102 c² - 20 a + 36 c = 0` has an integer solution `a`
  with `3 c / 2 ≤ a < 2 c`.
* `bestProb_four_five`: `p(4, 6) = p(4, 5)`. Here `c = 2` and `a = 3`.

The cubic is a smooth curve of genus one, so by Siegel's theorem it has only finitely many integer
points, and there are only finitely many ties for `k = 4`. This last step is not formalized.

**The idea.** By `bestProb_succ_lt_iff`, in case of a tie no relative rank may pass from "go on" to
"stop" without a stage in between at which both are equally good. Near the end it is right to take
every item that is third or fourth best so far, and the value of this rule is a polynomial
(`val_four_late`). The fourth best so far stops being worth taking exactly at `j = 2 (n + 1) / 3`
(going backwards), so this number must be an integer. From there on only the third best so far is
taken. The value is again a polynomial (`val_four_middle`), and the stage at which stopping and
going on are equally good is a zero of the cubic.
-/

open Finset

namespace Secretary.ExactRank

/-! ### Explicit formulas -/

/-- `n (n - 1) (n - 2) (n - 3)` for `n = N + 4`. -/
noncomputable def den (N : ℕ) : ℝ := ((N : ℝ) + 4) * (N + 3) * (N + 2) * (N + 1)

lemma den_pos (N : ℕ) : 0 < den N := by unfold den; positivity

/-- The chances that an item of relative rank `1, 2, 3, 4` is the fourth best of all. -/
lemma pay_four (N : ℕ) : ∀ d m : ℕ, m + d = N + 4 →
    pay (only 3) d m 0 * den N = m * d * (d - 1) * (d - 2) ∧
    pay (only 3) d m 1 * den N = 3 * m * (m - 1) * d * (d - 1) ∧
    pay (only 3) d m 2 * den N = 3 * m * (m - 1) * (m - 2) * d ∧
    pay (only 3) d m 3 * den N = m * (m - 1) * (m - 2) * (m - 3) := by
  intro d
  induction d with
  | zero =>
    intro m h
    obtain rfl : m = N + 4 := by omega
    refine ⟨by simp [pay, only], by simp [pay, only], by simp [pay, only], ?_⟩
    simp only [pay, only, den, ite_true]
    push_cast
    ring
  | succ d ih =>
    intro m h
    obtain ⟨h0, h1, h2, h3⟩ := ih (m + 1) (by omega)
    have h4 : pay (only 3) d (m + 1) 4 = 0 := pay_only_of_lt d (m + 1) 4 (by norm_num)
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast at h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [pay_succ, div_mul_eq_mul_div, div_eq_iff hm] <;> push_cast
    · linear_combination h1 + (m : ℝ) * h0
    · linear_combination 2 * h2 + ((m : ℝ) - 1) * h1
    · linear_combination 3 * h3 + ((m : ℝ) - 2) * h2
    · rw [h4]
      linear_combination ((m : ℝ) - 3) * h3

/-- One step of the backward recursion, written with the four relative ranks that matter. -/
lemma val_four_step {N d i : ℕ} (h : i + 1 + d = N + 4) (hi : 3 ≤ i) {v : ℝ}
    (hv : val (only 3) d (i + 1) * den N = v) :
    val (only 3) (d + 1) i * den N * (i + 1) =
      max (((i : ℝ) + 1) * d * (d - 1) * (d - 2)) v + max (3 * ((i : ℝ) + 1) * i * d * (d - 1)) v +
        max (3 * ((i : ℝ) + 1) * i * (i - 1) * d) v +
        max (((i : ℝ) + 1) * i * (i - 1) * (i - 2)) v + ((i : ℝ) - 3) * v := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩
  obtain ⟨h0, h1, h2, h3⟩ := pay_four N d (t + 3 + 1) h
  have key : ∀ (f : ℕ → ℝ) (w : ℝ), (∀ r, 4 ≤ r → f r = w) →
      ∑ r ∈ range (t + 3 + 1), f r = f 0 + f 1 + f 2 + f 3 + t * w := by
    intro f w hf
    rw [show t + 3 + 1 = 4 + t by omega, sum_range_add,
      sum_congr rfl fun x _ ↦ hf (4 + x) (by omega), sum_const, card_range, nsmul_eq_mul]
    simp [sum_range_succ]
  have hmax : ∀ x y : ℝ, max x y * den N = max (x * den N) (y * den N) := fun x y ↦
    max_mul_of_nonneg _ _ (den_pos N).le
  rw [mul_right_comm, val_succ_mul, key _ (val (only 3) d (t + 3 + 1)) fun r hr ↦ by
    rw [pay_only_of_lt d _ r (by omega), max_eq_right (val_nonneg _ _ _)]]
  rw [add_mul, add_mul, add_mul, add_mul, hmax, hmax, hmax, hmax, mul_assoc (t : ℝ), hv, h0, h1,
    h2, h3]
  push_cast
  have e1 : (t : ℝ) + 3 + 1 - 1 = t + 3 := by ring
  have e2 : (t : ℝ) + 3 + 1 - 2 = t + 3 - 1 := by ring
  have e3 : (t : ℝ) + 3 + 1 - 3 = t + 3 - 2 := by ring
  rw [e1, e2, e3, add_sub_cancel_right]

/-- **Near the end.** The value of going on after `m` items, as long as the fourth best so far is
worth taking from the next item on, that is, for `3 (m + 1) ≥ 2 (n + 1)`. -/
lemma val_four_late (N : ℕ) : ∀ d m : ℕ, m + d = N + 4 → (d = 0 ∨ 2 * (N + 5) ≤ 3 * (m + 1)) →
    val (only 3) d m * den N = m * (m - 1) * d * (2 * N + 4 - m) := by
  intro d
  induction d with
  | zero => intro m _ _; simp [val]
  | succ d ih =>
    intro m h hm
    have hm' : 2 * (N + 5) ≤ 3 * (m + 1) := by omega
    have hv := ih (m + 1) (by omega) (Or.inr (by omega))
    have hs := val_four_step (by omega) (by omega) hv
    obtain ⟨t, rfl⟩ : ∃ t, m = 2 * d + 1 + t := ⟨m - (2 * d + 1), by omega⟩
    have hN : (N : ℝ) = 3 * d + t - 2 := by
      have : ((2 * d + 1 + t + (d + 1) : ℕ) : ℝ) = ((N + 4 : ℕ) : ℝ) := by rw [h]
      push_cast at this; linarith
    have ht : (0 : ℝ) ≤ t * (t - 1) := by
      rcases t with _ | t
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    have hd : (0 : ℝ) ≤ d * ((d : ℝ) - 1) := by
      rcases d with _ | d
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast at hs ⊢
    rw [hN] at hs ⊢
    rw [max_eq_right, max_eq_right, max_eq_left, max_eq_left] at hs
    · have hne : (2 * (d : ℝ) + 1 + t) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hne
      rw [hs]; ring
    · rw [← sub_nonneg]
      have : 0 ≤ (2 * (d : ℝ) + 1 + t + 1) * (2 * d + 1 + t) * (3 * d * t + t * (t - 1)) := by
        positivity
      refine this.trans_eq ?_
      ring
    · rw [← sub_nonneg]
      have : 0 ≤ (2 * (d : ℝ) + 1 + t + 1) * (2 * d + 1 + t) * d * (2 * (d + 1 + t)) := by
        positivity
      refine this.trans_eq ?_
      ring
    · rw [← sub_nonneg]
      have : 0 ≤ (2 * (d : ℝ) + 1 + t + 1) * (2 * d + 1 + t) * d * (d + 1 + t) := by
        positivity
      refine this.trans_eq ?_
      ring
    · rw [← sub_nonneg]
      have : 0 ≤ (2 * (d : ℝ) + 1 + t + 1) *
          (d * ((d : ℝ) - 1) * (7 * d + 10) + 6 * d + 6 * d * d * t + d * (t * (t - 1))) := by
        positivity
      refine le_trans this (le_of_eq ?_)
      ring

/-! ### The cubic -/

/-- The cubic whose zeros are the stages at which it makes no difference whether one stops at the
third best so far. Here `n + 1 = 3 c`. -/
def cubic {R : Type*} [CommRing R] (a c : R) : R :=
  8 * a ^ 3 - 27 * a ^ 2 * c + 36 * c ^ 3 - 12 * a ^ 2 + 81 * a * c - 102 * c ^ 2 - 20 * a + 36 * c

/-- **In the middle.** As long as only the third best so far is worth taking, the value of going on
stays explicit. -/
lemma val_four_middle {N c d m : ℕ} (hc : N + 5 = 3 * c) (h3 : 3 ≤ c) (h : m + 1 + d = N + 4)
    (h1 : 3 * c ≤ 2 * (m + 1)) (h2 : m + 1 ≤ 2 * c) (hE : cubic ((m : ℝ) + 1) c ≤ 0)
    (hv : val (only 3) d (m + 1) * den N =
      3 * ((m : ℝ) + 1) * m * (m - 1) * d + (m + 1) * cubic ((m : ℝ) + 1) c / 2) :
    val (only 3) (d + 1) m * den N =
      3 * (m : ℝ) * (m - 1) * (m - 2) * (d + 1) + m * cubic (m : ℝ) c / 2 := by
  have hs := val_four_step h (by omega) hv
  obtain ⟨s, hs'⟩ : ∃ s, m + 1 + s = 2 * c := ⟨2 * c - (m + 1), by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, c = 2 * s + u := ⟨c - 2 * s, by omega⟩
  have hcR : (c : ℝ) = 2 * s + u := by rw [hu]; push_cast; ring
  have hmR : (m : ℝ) = 3 * s + 2 * u - 1 := by
    have : ((m + 1 + s : ℕ) : ℝ) = ((2 * c : ℕ) : ℝ) := by rw [hs']
    push_cast at this; linarith
  have hdR : (d : ℝ) = 3 * s + u - 1 := by
    have : ((m + 1 + d + 1 : ℕ) : ℝ) = ((3 * c : ℕ) : ℝ) := by rw [← hc]; congr 1; omega
    push_cast at this; linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have h3R : (3 : ℝ) ≤ 2 * s + u := by rw [← hcR]; exact_mod_cast h3
  have hi : (0 : ℝ) < 3 * s + 2 * u := by linarith
  -- two inequalities for natural numbers
  have k1 : (0 : ℝ) ≤ u * (2 * u - 1) * (u - 1) := by
    rcases u with _ | u
    · simp
    · push_cast
      have : (0 : ℝ) ≤ ((u : ℝ) + 1) * (2 * u + 1) * u := by positivity
      linarith
  have k0 : (0 : ℝ) ≤ u * (7 * u - 11) * (u - 1) := by
    rcases u with _ | _ | u
    · simp
    · simp
    · push_cast
      have : (0 : ℝ) ≤ ((u : ℝ) + 2) * (7 * u + 3) * (u + 1) := by positivity
      linarith
  have l1 : (0 : ℝ) ≤ s * (18 * s ^ 2 + 27 * s * u - 30 * s + 18 * u ^ 2 - 21 * u + 12) := by
    rcases s with _ | s
    · simp
    · push_cast
      have : (0 : ℝ) ≤ ((s : ℝ) + 1) *
        (18 * s ^ 2 + 6 * s + 27 * s * u + 18 * u ^ 2 + 6 * u) := by positivity
      linarith
  have l0 : (0 : ℝ) ≤ s * (126 * s ^ 2 + 189 * s * u - 138 * s + 90 * u ^ 2 - 147 * u + 36) := by
    rcases s with _ | s
    · simp
    · push_cast
      have : (0 : ℝ) ≤ ((s : ℝ) + 1) *
        (126 * s ^ 2 + 114 * s + 24 + 189 * s * u + 42 * u + 90 * u ^ 2) := by positivity
      linarith
  rw [max_eq_right, max_eq_right, max_eq_left, max_eq_right] at hs
  · have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    rw [hs, cubic, cubic, hmR, hcR, hdR]; ring
  · -- the fourth best so far is not worth taking
    rw [← sub_nonneg]
    have : 0 ≤ (3 * (s : ℝ) + 2 * u) * (3 * s * (6 * s + 3 * u - 4) * (7 * s + 4 * u - 3)) / 2 := by
      have a1 : (0 : ℝ) ≤ 6 * s + 3 * u - 4 := by linarith
      have a2 : (0 : ℝ) ≤ 7 * s + 4 * u - 3 := by linarith
      positivity
    refine this.trans_eq ?_
    rw [cubic, hmR, hcR, hdR]; ring
  · -- the third best so far is
    have : ((m : ℝ) + 1) * cubic ((m : ℝ) + 1) c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hE
    linarith
  · rw [← sub_nonneg]
    have := mul_nonneg hi.le (add_nonneg l1 k1)
    have h' := mul_nonneg hi.le k1
    refine le_trans (b := ((3 * (s : ℝ) + 2 * u) *
      (s * (18 * s ^ 2 + 27 * s * u - 30 * s + 18 * u ^ 2 - 21 * u + 12) +
        2 * (u * (2 * u - 1) * (u - 1)))) / 2) (by linarith) (le_of_eq ?_)
    rw [cubic, hmR, hcR, hdR]; ring
  · rw [← sub_nonneg]
    have := mul_nonneg hi.le l0
    have h' := mul_nonneg hi.le k0
    refine le_trans (b := ((3 * (s : ℝ) + 2 * u) *
      (s * (126 * s ^ 2 + 189 * s * u - 138 * s + 90 * u ^ 2 - 147 * u + 36) +
        2 * (u * (7 * u - 11) * (u - 1)))) / 2) (by linarith) (le_of_eq ?_)
    rw [cubic, hmR, hcR, hdR]; ring

/-- Just below `3 c / 2` the cubic is positive. -/
lemma cubic_pos {m c : ℕ} (hc : 2 ≤ c) (h1 : 2 * m < 3 * c) (h2 : 3 * c ≤ 2 * (m + 1)) :
    0 < cubic (m : ℝ) c := by
  rcases Nat.even_or_odd' c with ⟨e, rfl | rfl⟩
  · obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    obtain rfl : m = 3 * f + 2 := by omega
    have : (0 : ℝ) < 6 * (f + 1) * (f + 6) * (3 * f + 1) := by positivity
    refine this.trans_eq ?_
    rw [cubic]; push_cast; ring
  · obtain rfl : m = 3 * e + 1 := by omega
    have he : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
    have : (0 : ℝ) < 3 * e * (6 * e ^ 2 + 17 * e + 3) := by positivity
    refine this.trans_eq ?_
    rw [cubic]; push_cast; ring

/-! ### Ties -/

/-- In case of a tie no decision is reversed from one stage to the next. -/
lemma no_reversal {N : ℕ} (h : bestProb 4 (N + 4 + 1) = bestProb 4 (N + 4)) {d m r : ℕ}
    (hm : m + 1 + d = N + 4) (hr : r < m) :
    0 ≤ (pay (only 3) (d + 1) m r * den N - val (only 3) (d + 1) m * den N) *
      (pay (only 3) d (m + 1) r * den N - val (only 3) d (m + 1) * den N) := by
  by_contra hc
  push Not at hc
  refine ((bestProb_succ_lt_iff (k := 4) (n := N + 4) (by norm_num) (by omega)).mpr
    ⟨m + 1, r + 1, by omega, by omega, by omega, ?_⟩).ne h
  rw [show N + 4 = 3 + N + 1 by ring, show (4 : ℕ) = 3 + 1 from rfl, Nat.add_sub_cancel,
    stopChance_succ (d := d + 1) (by omega) hr, stopChance_succ (d := d) (by omega) (by omega),
    goOn, goOn, show 3 + N + 1 - m = d + 1 by omega, show 3 + N + 1 - (m + 1) = d by omega,
    Nat.add_sub_cancel]
  rw [← sub_mul, ← sub_mul, mul_mul_mul_comm] at hc
  exact (neg_iff_pos_of_mul_neg hc).mpr (mul_pos (den_pos N) (den_pos N))

/-- A tie for `k = 4` is only possible if `3` divides `n + 1`. -/
lemma three_dvd_of_tie {N : ℕ} (h : bestProb 4 (N + 4 + 1) = bestProb 4 (N + 4)) : 3 ∣ N + 5 := by
  by_contra h3
  rcases N with _ | _ | N
  · norm_num [bestProb, val, pay, only, sum_range_succ, max_def] at h
  · exact h3 ⟨2, rfl⟩
  · -- `m + 1` is the first stage at which the fourth best so far is worth taking
    obtain ⟨m, d, hm, h1, h2⟩ : ∃ m d : ℕ, m + 1 + d = N + 2 + 4 ∧
        2 * (N + 2 + 5) < 3 * (m + 1) ∧ 3 * m < 2 * (N + 2 + 5) :=
      ⟨(2 * (N + 2 + 5)) / 3, N + 2 + 4 - ((2 * (N + 2 + 5)) / 3 + 1), by omega, by omega, by omega⟩
    have hr := no_reversal (N := N + 2) h (d := d) (m := m) (r := 3) hm (by omega)
    have v1 := val_four_late (N + 2) d (m + 1) hm (Or.inr (by omega))
    have v0 := val_four_late (N + 2) (d + 1) m (by omega) (Or.inr (by omega))
    rw [(pay_four (N + 2) d (m + 1) hm).2.2.2, (pay_four (N + 2) (d + 1) m (by omega)).2.2.2,
      v1, v0] at hr
    have hd : (d : ℝ) = N + 5 - m := by
      have : ((m + 1 + d : ℕ) : ℝ) = ((N + 2 + 4 : ℕ) : ℝ) := by rw [hm]
      push_cast at this; linarith
    have h1' : (0 : ℝ) < 3 * (m + 1) - 2 * (N + 7) := by
      have : ((2 * (N + 2 + 5) : ℕ) : ℝ) < ((3 * (m + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at this; linarith
    have h2' : (0 : ℝ) < 2 * (N + 7) - 3 * m := by
      have : ((3 * m : ℕ) : ℝ) < ((2 * (N + 2 + 5) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at this; linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : ((2 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      push_cast at this; linarith
    have hm0 : (0 : ℝ) < m := by linarith
    have hpos : 0 < (m * ((m : ℝ) - 1) * (N + 3) * (2 * (N + 7) - 3 * m)) *
        ((m + 1) * m * (N + 3) * (3 * (m + 1) - 2 * (N + 7))) := by positivity
    push_cast at hr
    rw [hd] at hr
    refine absurd hr (not_le.mpr ?_)
    rw [← neg_pos]
    refine hpos.trans_eq ?_
    ring

/-- **Ties for the fourth best item.** If `p(4, n + 1) = p(4, n)`, then `n + 1 = 3 c`, and the cubic
has an integer zero `a` with `3 c / 2 ≤ a < 2 c`. -/
theorem bestProb_four_tie {n : ℕ} (hn : 4 ≤ n) (h : bestProb 4 (n + 1) = bestProb 4 n) :
    ∃ a c : ℕ, n + 1 = 3 * c ∧ 3 * c ≤ 2 * a ∧ a < 2 * c ∧ cubic (a : ℤ) c = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  obtain ⟨c, hc⟩ := three_dvd_of_tie h
  rcases Nat.lt_or_ge c 3 with h3 | h3
  · obtain rfl : c = 2 := by omega
    exact ⟨3, 2, by omega, by norm_num, by norm_num, by norm_num [cubic]⟩
  by_contra hno
  have hne : ∀ a : ℕ, 3 * c ≤ 2 * a → a < 2 * c → cubic (a : ℝ) c ≠ 0 := by
    intro a h1 h2 h0
    refine hno ⟨a, c, by omega, h1, h2, ?_⟩
    unfold cubic at h0 ⊢
    exact_mod_cast h0
  have hcR : (N : ℝ) = 3 * c - 5 := by
    have : ((N + 5 : ℕ) : ℝ) = ((3 * c : ℕ) : ℝ) := by rw [hc]
    push_cast at this; linarith
  have h3R : (3 : ℝ) ≤ c := by exact_mod_cast h3
  -- going backwards from `2 c`, the third best so far would always stay worth taking
  have key : ∀ t m d : ℕ, m + t = 2 * c → m + d = N + 4 → 3 * c ≤ 2 * (m + 1) →
      val (only 3) d m * den N =
        3 * (m : ℝ) * (m - 1) * (m - 2) * d + m * cubic (m : ℝ) c / 2 ∧ cubic (m : ℝ) c < 0 := by
    intro t
    induction t with
    | zero =>
      intro m d hm hd _
      obtain rfl : m = 2 * c := by omega
      have hdR : (d : ℝ) = c - 1 := by
        have : ((2 * c + d : ℕ) : ℝ) = ((N + 4 : ℕ) : ℝ) := by rw [hd]
        push_cast at this; linarith
      constructor
      · rw [val_four_late N d (2 * c) hd (Or.inr (by omega)), hdR, hcR, cubic]
        push_cast; ring
      · have : (0 : ℝ) < 4 * c * (c - 1) * (2 * c - 1) := by
          have a1 : (0 : ℝ) < c - 1 := by linarith
          have a2 : (0 : ℝ) < 2 * c - 1 := by linarith
          have a3 : (0 : ℝ) < c := by linarith
          positivity
        rw [← neg_pos]
        refine this.trans_eq ?_
        rw [cubic]; push_cast; ring
    | succ t ih =>
      intro m d hm hd hlow
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      obtain ⟨hv, hneg⟩ := ih (m + 1) d (by omega) (by omega) (by omega)
      have hv' : val (only 3) d (m + 1) * den N =
          3 * ((m : ℝ) + 1) * m * (m - 1) * d + (m + 1) * cubic ((m : ℝ) + 1) c / 2 := by
        rw [hv]; push_cast; ring
      rw [Nat.cast_succ] at hneg
      have hv0 := val_four_middle hc h3 (by omega) hlow (by omega) hneg.le hv'
      refine ⟨by rw [hv0]; push_cast; ring, ?_⟩
      have hr := no_reversal h (d := d) (m := m) (r := 2) (by omega) (by omega)
      rw [(pay_four N d (m + 1) (by omega)).2.2.1, (pay_four N (d + 1) m (by omega)).2.2.1,
        hv', hv0] at hr
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hle : cubic (m : ℝ) c ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have h1 : 0 < (m * cubic (m : ℝ) c) * ((m + 1) * -cubic ((m : ℝ) + 1) c) :=
          mul_pos (mul_pos hm0 hpos) (mul_pos (by positivity) (by linarith))
        push_cast at hr
        nlinarith [h1, hr]
      rcases Nat.lt_or_ge (2 * m) (3 * c) with h4 | h4
      · exact absurd (cubic_pos (by omega) h4 hlow) (not_lt.mpr hle)
      · exact lt_of_le_of_ne hle (hne m h4 (by omega))
  obtain ⟨m, d, t, h1, h2, h4, h5⟩ : ∃ m d t : ℕ, m + t = 2 * c ∧ m + d = N + 4 ∧
      3 * c ≤ 2 * (m + 1) ∧ 2 * m < 3 * c :=
    ⟨(3 * c - 1) / 2, N + 4 - (3 * c - 1) / 2, 2 * c - (3 * c - 1) / 2, by omega, by omega,
      by omega, by omega⟩
  exact absurd (key t m d h1 h2 h4).2 (not_lt.mpr (cubic_pos (by omega) h5 h4).le)

/-- **No ties if `3` does not divide `n + 1`:** then `p(4, n + 1) < p(4, n)`. -/
theorem bestProb_four_lt {n : ℕ} (hn : 4 ≤ n) (h : ¬ 3 ∣ n + 1) :
    bestProb 4 (n + 1) < bestProb 4 n := by
  refine lt_of_le_of_ne (bestProb_succ_le (by norm_num) hn) fun he ↦ h ?_
  obtain ⟨_, c, hc, _⟩ := bestProb_four_tie hn he
  exact ⟨c, hc⟩

/-- There is a tie for `n = 5`: `p(4, 6) = p(4, 5)`. -/
theorem bestProb_four_five : bestProb 4 6 = bestProb 4 5 := by
  rw [bestProb_symm (k := 4) (n := 6) (by norm_num) (by norm_num),
    bestProb_symm (k := 4) (n := 5) (by norm_num) (by norm_num)]
  norm_num [bestProb, val, pay, only, sum_range_succ, max_def]

end Secretary.ExactRank
