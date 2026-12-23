/-
Copyright (c) 2026 Rafael Proença. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Rafael Proença
-/
import SecretaryProblem.TieCriterion

/-!
# Picking the k-th best item: for every k, ties are integer points on a curve

Let `p(k, n)` be the best chance of stopping exactly at the `k`-th best of `n` items.
`bestProb_tie_curve`: let `k = m + 3 ≥ 5` and `n ≥ 120 k`. If `p(k, n + 1) = p(k, n)`, then there
are natural numbers `u` and `d ≥ 2` with `u + d = n + 1 - k` that satisfy an explicit polynomial
equation of degree `m + 2`.

By Siegel's theorem on integral points this leaves only finitely many ties for each `k ≥ 6`. That
last step is not formalized.

**The idea.** Go backwards from the last item. At first only the relative ranks `k` and `k - 1` are
worth taking, and the value of going on is explicit (`goOn_late`). The first change is that rank
`k - 2` becomes worth taking (`rank_top`, `rank_next`, `rank_low` say that the other ranks do not
change before). By `bestProb_succ_lt_iff`, in case of a tie there must be a stage at which stopping
at rank `k - 2` and going on are equally good, and this is the equation.
-/

open Finset

namespace Secretary.ExactRank

/-! ### Rising products -/

/-- `(x + 1) (x + 2) ⋯ (x + m)`. -/
noncomputable def rise (m x : ℕ) : ℝ := ((x + 1).ascFactorial m : ℕ)

lemma rise_pos (m x : ℕ) : 0 < rise m x := by
  unfold rise; exact_mod_cast Nat.ascFactorial_pos _ _

lemma rise_step (m x : ℕ) : ((x : ℝ) + 1) * rise m (x + 1) = (x + 1 + m) * rise m x := by
  have h := Nat.succ_ascFactorial (x + 1) m
  unfold rise
  exact_mod_cast h

/-- `rise m (w + e) / rise m w ≤ ((w + e + 1) / (w + 1)) ^ m`. -/
lemma rise_le (w e : ℕ) : ∀ m : ℕ,
    rise m (w + e) * ((w : ℝ) + 1) ^ m ≤ ((w : ℝ) + e + 1) ^ m * rise m w := by
  intro m
  induction m with
  | zero => simp [rise]
  | succ m ih =>
    have h1 : ∀ x : ℕ, rise (m + 1) x = ((x : ℝ) + 1 + m) * rise m x := by
      intro x; unfold rise; rw [Nat.ascFactorial_succ]; push_cast; ring
    rw [h1, h1, pow_succ, pow_succ]
    push_cast
    have h2 : ((w : ℝ) + e + 1 + m) * (w + 1) ≤ (w + e + 1) * (w + 1 + m) := by
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    calc ((w : ℝ) + e + 1 + m) * rise m (w + e) * ((w + 1) ^ m * (w + 1))
        = (((w : ℝ) + e + 1 + m) * (w + 1)) * (rise m (w + e) * (w + 1) ^ m) := by ring
      _ ≤ (((w : ℝ) + e + 1) * (w + 1 + m)) * ((w + e + 1) ^ m * rise m w) := by
          refine mul_le_mul h2 ih ?_ (by positivity)
          exact mul_nonneg (rise_pos _ _).le (by positivity)
      _ = _ := by ring

/-! ### The payoffs of the three highest ranks -/

/-- Neighbouring relative ranks. -/
lemma stopChance_ratio {k n j r : ℕ} (hr : 1 ≤ r) (hrj : r < j) (hrk : r < k) (hkn : k ≤ n) :
    stopChance k n j r * (((k : ℝ) - r) * (j - r)) =
      stopChance k n j (r + 1) * (r * ((n : ℝ) - k - (j - r - 1))) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨x, rfl⟩ : ∃ x, j = s + 1 + x + 1 := ⟨j - s - 2, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = K + 1 + N := ⟨n - K - 1, by omega⟩
  have h1 := choose_step K s
  have h2 := choose_step N x
  rw [stopChance, stopChance, ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
    show K + 1 - 1 = K by omega, show s + 1 - 1 = s by omega, show s + 1 + 1 - 1 = s + 1 by omega,
    show K + 1 + N - (K + 1) = N by omega, show s + 1 + x + 1 - (s + 1) = x + 1 by omega,
    show s + 1 + x + 1 - (s + 1 + 1) = x by omega, div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  push_cast
  have e1 : (K : ℝ) + 1 - (s + 1) = K - s := by ring
  have e2 : (s : ℝ) + 1 + x + 1 - (s + 1) = x + 1 := by ring
  have e3 : (K : ℝ) + 1 + N - (K + 1) - (x + 1 - 1) = N - x := by ring
  rw [e1, e2, e3]
  calc (K.choose s : ℝ) * (N.choose (x + 1)) * ((K - s) * (x + 1))
      = ((K.choose s : ℝ) * (K - s)) * ((N.choose (x + 1) : ℝ) * (x + 1)) := by ring
    _ = ((K.choose (s + 1) : ℝ) * (s + 1)) * ((N.choose x : ℝ) * (N - x)) := by rw [h1, h2]
    _ = _ := by ring

/-- `n (n - 1) ⋯ (n - k + 1)`. -/
noncomputable def fall (k n : ℕ) : ℝ := (n.descFactorial k : ℕ)

lemma fall_pos {k n : ℕ} (h : k ≤ n) : 0 < fall k n := by
  unfold fall; exact_mod_cast Nat.descFactorial_pos.mpr h

section
variable (m u d : ℕ)

/-- Rank `k = m + 3` after `j = u + m + 2` of `n = u + d + m + 2` items. -/
lemma stop_top (hu : 1 ≤ u) : stopChance (m + 3) (u + d + m + 2) (u + m + 2) (m + 3) *
    fall (m + 3) (u + d + m + 2) = ((u : ℝ) + m + 2) * (u + m + 1) * (u * rise m u) := by
  have h0 : ((u + d + m + 2).choose (u + m + 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h1 := Nat.choose_mul (n := u + d + m + 2) (k := u + m + 2) (s := m + 3)
    (by omega)
  have h2 : (u + m + 2).descFactorial (m + 3) =
      (u + m + 2) * ((u + m + 1) * (u * (u + 1).ascFactorial m)) := by
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.descFactorial_succ,
      Nat.add_descFactorial_eq_ascFactorial, Nat.add_sub_cancel]
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h2
  rw [stopChance, ite_eq_left ⟨by omega, by omega⟩, Nat.choose_self, div_mul_eq_mul_div,
    div_eq_iff h0, fall, rise, Nat.descFactorial_eq_factorial_mul_choose]
  have h3 : ((m + 3).factorial : ℝ) * (u + m + 2).choose (m + 3) =
      (u + m + 2) * ((u + m + 1) * (u * (u + 1).ascFactorial m)) := by exact_mod_cast h2
  have h4 : ((u + d + m + 2).choose (u + m + 2) : ℝ) * (u + m + 2).choose (m + 3) =
      (u + d + m + 2).choose (m + 3) * (u + d + m + 2 - (m + 3)).choose (u + m + 2 - (m + 3)) := by
    exact_mod_cast h1
  have e1 : u + d + m + 2 - (m + 3) = u + d - 1 := by omega
  have e2 : u + m + 2 - (m + 3) = u - 1 := by omega
  rw [e1, e2] at h4 ⊢
  push_cast
  linear_combination ((u + d + m + 2).choose (u + m + 2) : ℝ) * h3 - ((m + 3).factorial : ℝ) * h4

/-- Rank `k - 1`. -/
lemma stop_next (hu : 1 ≤ u) : stopChance (m + 3) (u + d + m + 2) (u + m + 2) (m + 2) *
    fall (m + 3) (u + d + m + 2) =
      ((u : ℝ) + m + 2) * (u + m + 1) * ((m + 2) * d * rise m u) := by
  have hu' : (u : ℝ) ≠ 0 := by positivity
  have h := stopChance_ratio (k := m + 3) (n := u + d + m + 2) (j := u + m + 2) (r := m + 2)
    (by omega) (by omega) (by omega) (by omega)
  have ht := stop_top m u d hu
  push_cast at h
  apply mul_right_cancel₀ hu'
  linear_combination fall (m + 3) (u + d + m + 2) * h + ((m : ℝ) + 2) * d * ht

/-- Rank `k - 2`. -/
lemma stop_third (hu : 1 ≤ u) : stopChance (m + 3) (u + d + m + 2) (u + m + 2) (m + 1) *
    fall (m + 3) (u + d + m + 2) * (2 * (u + 1)) =
      ((u : ℝ) + m + 2) * (u + m + 1) * ((m + 1) * (m + 2) * d * (d - 1) * rise m u) := by
  have h := stopChance_ratio (k := m + 3) (n := u + d + m + 2) (j := u + m + 2) (r := m + 1)
    (by omega) (by omega) (by omega) (by omega)
  have ht := stop_next m u d hu
  push_cast at h
  linear_combination fall (m + 3) (u + d + m + 2) * h + ((m : ℝ) + 1) * (d - 1) * ht

/-- Lower ranks are worse than rank `k - 2`. -/
lemma stop_low (hu : 1 ≤ u) (h : (m : ℝ) * (d - 2) ≤ 3 * (u + 2)) {r : ℕ} (hr : 1 ≤ r)
    (hrm : r ≤ m + 1) :
    stopChance (m + 3) (u + d + m + 2) (u + m + 2) r ≤
      stopChance (m + 3) (u + d + m + 2) (u + m + 2) (m + 1) := by
  have hnn : ∀ s, 0 ≤ stopChance (m + 3) (u + d + m + 2) (u + m + 2) s := by
    intro s; unfold stopChance; split_ifs <;> positivity
  obtain ⟨t, ht⟩ : ∃ t, r + t = m + 1 := ⟨m + 1 - r, by omega⟩
  induction t generalizing r with
  | zero => rw [show r = m + 1 by omega]
  | succ t ih =>
    refine le_trans ?_ (ih (r := r + 1) (by omega) (by omega) (by omega))
    have h1 := stopChance_ratio (k := m + 3) (n := u + d + m + 2) (j := u + m + 2) (r := r)
      hr (by omega) (by omega) (by omega)
    have hm : (m : ℝ) = r + t := by
      have : ((r + (t + 1) : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [ht]
      push_cast at this; linarith
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hpos : (0 : ℝ) < (((m + 3 : ℕ) : ℝ) - r) * (((u + m + 2 : ℕ) : ℝ) - r) := by
      push_cast; rw [hm]
      have e1 : (r : ℝ) + t + 3 - r = t + 3 := by ring
      have e2 : (u : ℝ) + (r + t) + 2 - r = u + t + 2 := by ring
      rw [e1, e2]; positivity
    refine le_of_mul_le_mul_right ?_ hpos
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (hnn _)
    push_cast
    rw [hm] at h ⊢
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    rcases le_or_gt (d : ℝ) 2 with hd | hd
    · nlinarith [mul_nonneg ht0 hu0, mul_nonneg ht0 ht0, mul_nonneg ht0 (by linarith : (0:ℝ) ≤ r),
        mul_nonneg (by linarith : (0:ℝ) ≤ r) (by linarith : (0:ℝ) ≤ 2 - (d:ℝ))]
    · nlinarith [mul_nonneg ht0 hu0, mul_nonneg ht0 ht0, mul_nonneg ht0 (by linarith : (0:ℝ) ≤ r),
        mul_nonneg ht0 (by linarith : (0:ℝ) ≤ (d:ℝ) - 2)]

end

/-! ### The value of going on near the end -/

/-- The value of going on with `d` items left, times `rise m u`, in units in which rank `k` is
worth `m u (rise m u)`. -/
noncomputable def lateVal (m u d : ℕ) : ℝ :=
  2 * ((u : ℝ) + d) * rise m (u + d) - (((m : ℝ) + 2) * (u + d) - m * u) * rise m u

lemma lateVal_step (m u d : ℕ) : ((u : ℝ) + 1 + m) * lateVal m u (d + 1) =
    rise m (u + 1) * (m * (u + 1) + m * (m + 2) * d) + (u + 1 + m) * lateVal m (u + 1) d := by
  have h := rise_step m u
  unfold lateVal
  rw [show u + (d + 1) = u + 1 + d by omega]
  push_cast
  linear_combination (((m : ℝ) + 2) * (u + (d + 1)) - m * u) * h

lemma lateVal_one (m u : ℕ) : lateVal m u 1 = m * rise m u := by
  have h := rise_step m u
  unfold lateVal
  push_cast
  linear_combination 2 * h

/-- Ranks `k` and `k - 1` are worth taking, the lower ranks are not. -/
def Late (m w e : ℕ) : Prop :=
  lateVal m w e ≤ m * w * rise m w ∧ lateVal m w e ≤ m * (m + 2) * e * rise m w ∧
    (m : ℝ) * (m + 1) * (m + 2) * e * (e - 1) * rise m w ≤ 2 * (w + 1) * lateVal m w e ∧
    (m : ℝ) * (e - 2) ≤ 3 * (w + 2)

/-- **The value near the end**, as long as exactly the ranks `k` and `k - 1` are worth taking. -/
theorem goOn_late {m : ℕ} (hm : 1 ≤ m) : ∀ d u : ℕ,
    (∀ e w, w + e = u + d → e < d → Late m w e) →
    goOn (m + 3) (u + d + m + 2) (u + m + 2) * fall (m + 3) (u + d + m + 2) * m =
      ((u : ℝ) + m + 2) * (u + m + 1) * lateVal m u d := by
  intro d
  induction d with
  | zero =>
    intro u _
    have e : u + 0 = u := by omega
    unfold lateVal
    rw [e, goOn_last]
    push_cast
    ring
  | succ d ih =>
    intro u acc
    have hV := ih (u + 1) fun e w h1 h2 ↦ acc e w (by omega) (by omega)
    obtain ⟨a1, a2, a3, a4⟩ := acc d (u + 1) (by omega) (by omega)
    have hF : 0 < fall (m + 3) (u + 1 + d + m + 2) := fall_pos (by omega)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have y3 := stop_top m (u + 1) d (by omega)
    have y2 := stop_next m (u + 1) d (by omega)
    have y1 := stop_third m (u + 1) d (by omega)
    have low := fun r h1 h2 ↦ stop_low m (u + 1) d (by omega) a4 (r := r) h1 h2
    have hrec := goOn_pred (k := m + 3) (n := u + 1 + d + m + 2) (j := u + 1 + m + 2)
      (by omega) (by omega) (by omega) (by omega)
    have hstep := lateVal_step m u d
    rw [show u + (d + 1) + m + 2 = u + 1 + d + m + 2 by omega]
    rw [show u + 1 + m + 2 - 1 = u + m + 2 by omega] at hrec
    have hR := rise_pos m (u + 1)
    set F := fall (m + 3) (u + 1 + d + m + 2)
    set V := goOn (m + 3) (u + 1 + d + m + 2) (u + 1 + m + 2) with hVdef
    set y := stopChance (m + 3) (u + 1 + d + m + 2) (u + 1 + m + 2) with hy
    push_cast at hV y1 y2 y3 a1 a2 a3 hrec
    have hj : (0 : ℝ) < ((u : ℝ) + 1 + m + 2) * (u + 1 + m + 1) := by positivity
    have hV0 : 0 ≤ V := val_nonneg _ _ _
    have b3 : V ≤ y (m + 3) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hF hm0)
      have := mul_le_mul_of_nonneg_left a1 hj.le
      linear_combination this + hV - (m : ℝ) * y3
    have b2 : V ≤ y (m + 2) := by
      refine le_of_mul_le_mul_right ?_ (mul_pos hF hm0)
      have := mul_le_mul_of_nonneg_left a2 hj.le
      linear_combination this + hV - (m : ℝ) * y2
    have b1 : y (m + 1) ≤ V := by
      refine le_of_mul_le_mul_right ?_
        (mul_pos (mul_pos hF hm0) (by positivity : (0 : ℝ) < 2 * ((u : ℝ) + 1 + 1)))
      have := mul_le_mul_of_nonneg_left a3 hj.le
      linear_combination this + (m : ℝ) * y1 - 2 * ((u : ℝ) + 1 + 1) * hV
    have hmax : ∀ r ∈ Icc 1 (u + 1 + m + 2), max (y r) V =
        V + (if r = m + 2 then y (m + 2) - V else 0) +
          (if r = m + 3 then y (m + 3) - V else 0) := by
      intro r hr
      rw [mem_Icc] at hr
      rcases lt_trichotomy r (m + 2) with h | h | h
      · rw [max_eq_right ((low r hr.1 (by omega)).trans b1), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        ring
      · subst h
        rw [max_eq_left b2, ite_eq_left rfl, ite_eq_right (by omega)]
        ring
      · rcases (show m + 3 ≤ r by omega).eq_or_lt with h' | h'
        · subst h'
          rw [max_eq_left b3, ite_eq_right (by omega), ite_eq_left rfl]
          ring
        · have hz : y r = 0 := by
            rw [hy]
            unfold stopChance
            rw [ite_eq_left ⟨hr.1, hr.2⟩, Nat.choose_eq_zero_of_lt (by omega)]
            simp
          rw [hz, max_eq_right hV0, ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
    have hsum : ∑ r ∈ Icc 1 (u + 1 + m + 2), max (y r) V =
        ((u : ℝ) + 1 + m) * V + y (m + 2) + y (m + 3) := by
      rw [sum_congr rfl hmax, sum_add_distrib, sum_add_distrib, sum_const, sum_ite_eq',
        sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨by omega, by omega⟩),
        ite_eq_left (mem_Icc.mpr ⟨by omega, by omega⟩), Nat.card_Icc, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum] at hrec
    have hj0 : ((u : ℝ) + 1 + m + 2) ≠ 0 := by positivity
    rw [hrec, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hj0]
    linear_combination ((u : ℝ) + 1 + m) * hV + (m : ℝ) * y2 + (m : ℝ) * y3 -
      ((u : ℝ) + 1 + m + 2) * (u + 1 + m + 1) * hstep

/-! ### Which rank changes first -/

/-- Rank `k - 2` is worth taking. -/
def Turn (m w e : ℕ) : Prop :=
  2 * ((w : ℝ) + 1) * lateVal m w e ≤ (m : ℝ) * (m + 1) * (m + 2) * e * (e - 1) * rise m w

/-- Rank `k` is worth taking as long as `2 rise m (w + e) ≤ (m + 2) rise m w`. -/
lemma rank_top {m w e : ℕ} (h : 2 * rise m (w + e) ≤ (m + 2) * rise m w) :
    lateVal m w e ≤ m * w * rise m w := by
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (w : ℝ) + e)
  unfold lateVal
  linear_combination this

lemma lt_of_not_turn {m w e : ℕ} (hm : 1 ≤ m) (h : 2 * rise m (w + e) ≤ (m + 2) * rise m w)
    (hT : ¬ Turn m w e) :
    ((m : ℝ) + 1) * (m + 2) * (e * (e - 1)) < 2 * (w * (w + 1)) := by
  have h1 := mul_le_mul_of_nonneg_left (rank_top h) (by positivity : (0 : ℝ) ≤ 2 * ((w : ℝ) + 1))
  have h2 := not_le.mp hT
  have h3 : (0 : ℝ) < m * rise m w := mul_pos (by exact_mod_cast hm) (rise_pos _ _)
  refine lt_of_mul_lt_mul_right ?_ h3.le
  linear_combination h2 + h1

/-- The lower ranks are worse than rank `k - 2`. -/
lemma rank_low {m w e : ℕ} (h : ((m : ℝ) + 1) * (m + 2) * (e * (e - 1)) < 2 * (w * (w + 1))) :
    (m : ℝ) * (e - 2) ≤ 3 * (w + 2) := by
  by_contra hc
  push Not at hc
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have he : (2 : ℝ) < e := by
    by_contra h'
    push Not at h'
    nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ 2 - (e : ℝ))]
  have h1 : (3 * ((w : ℝ) + 2)) ^ 2 < (m * (e - 2)) ^ 2 :=
    pow_lt_pow_left₀ hc (by positivity) two_ne_zero
  have h2 : ((m : ℝ) * (e - 2)) ^ 2 ≤ (m + 1) * (m + 2) * (e * (e - 1)) := by
    have e1 : (m : ℝ) ^ 2 ≤ (m + 1) * (m + 2) := by nlinarith
    have e2 : ((e : ℝ) - 2) ^ 2 ≤ e * (e - 1) := by nlinarith
    calc ((m : ℝ) * (e - 2)) ^ 2 = m ^ 2 * (e - 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul e1 e2 (by positivity) (by positivity)
  nlinarith

lemma pow_sub_one_le {x : ℝ} (hx : 0 ≤ x) : ∀ m : ℕ,
    (1 + x) * ((1 + x) ^ m - 1) ≤ m * x * (1 + x) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 + x)
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ (1 + x) ^ m - 1), mul_nonneg hx hx]

/-- Rank `k - 1` is worth taking as long as rank `k` is. -/
lemma rank_next {m w e : ℕ} (hm : 2 ≤ m) (h : 2 * rise m (w + e) ≤ (m + 2) * rise m w) :
    lateVal m w e ≤ m * (m + 2) * e * rise m w := by
  have hR := rise_pos m w
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  suffices hs : 2 * ((w : ℝ) + e) * (rise m (w + e) - rise m w) ≤ m * (m + 3) * e * rise m w by
    unfold lateVal
    linear_combination hs
  rcases le_or_gt ((w : ℝ) + e) ((m + 3) * e) with hc | hc
  · have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (w : ℝ) + e)
    have h2 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ m * rise m w)
    linear_combination h1 + h2
  · set x : ℝ := e / (w + 1) with hx
    have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
    have hx0 : 0 ≤ x := by positivity
    have hxe : ((w : ℝ) + 1) * x = e := by rw [hx]; field_simp
    have hxm : (m + 2) * x ≤ 1 := by
      rw [hx, ← mul_div_assoc, div_le_one hw1]; linarith
    have hpow : 2 * (1 + x) ^ m ≤ m + 3 := by
      rcases hm.eq_or_lt with h2 | h2
      · subst h2; push_cast at hxm ⊢; nlinarith
      · have h3 : (3 : ℝ) ≤ m := by exact_mod_cast h2
        have h4 : (1 + x) ^ m ≤ Real.exp 1 := by
          calc (1 + x) ^ m ≤ Real.exp x ^ m :=
                pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) m
            _ = Real.exp (m * x) := by rw [← Real.exp_natCast_mul]
            _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith)
        linarith [Real.exp_one_lt_d9]
    have h5 : rise m (w + e) ≤ (1 + x) ^ m * rise m w := by
      have h6 := rise_le w e m
      have h7 : (w : ℝ) + e + 1 = (1 + x) * (w + 1) := by linear_combination -hxe
      rw [h7, mul_pow] at h6
      refine le_of_mul_le_mul_right ?_ (pow_pos hw1 m)
      linear_combination h6
    have h8 := pow_sub_one_le hx0 m
    have h9 : 1 ≤ (1 + x) ^ m := one_le_pow₀ (by linarith)
    calc 2 * ((w : ℝ) + e) * (rise m (w + e) - rise m w)
        ≤ 2 * ((w + 1) * (1 + x)) * (((1 + x) ^ m - 1) * rise m w) := by
          refine mul_le_mul (by linear_combination (-2 : ℝ) * hxe) (by linarith) ?_ (by positivity)
          have : rise m w ≤ rise m (w + e) := by
            unfold rise
            exact_mod_cast Nat.ascFactorial_le m (by omega : w + 1 ≤ w + e + 1)
          linarith
      _ = 2 * (w + 1) * rise m w * ((1 + x) * ((1 + x) ^ m - 1)) := by ring
      _ ≤ 2 * (w + 1) * rise m w * (m * x * (1 + x) ^ m) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = m * ((w + 1) * x) * rise m w * (2 * (1 + x) ^ m) := by ring
      _ ≤ m * ((w + 1) * x) * rise m w * (m + 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = m * (m + 3) * e * rise m w := by rw [hxe]; ring

/-- While rank `k - 2` is not worth taking, only a small part of the items is left. -/
lemma pow_ratio {m : ℕ} (hm : 2 ≤ m) {e w : ℕ} (hM : 119 * m + 358 ≤ w + 1 + e)
    (h : ((m : ℝ) + 1) * (m + 2) * (e * (e - 1)) < 2 * (((w : ℝ) + 1) * (w + 1 + 1))) :
    2 * ((w : ℝ) + 1 + (e + 1)) ^ m ≤ (m + 2) * (w + 1) ^ m := by
  have hM' : 119 * (m : ℝ) + 358 ≤ w + 1 + e := by exact_mod_cast hM
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hw1 : (1 : ℝ) ≤ (w : ℝ) + 1 := by linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]
  set W : ℝ := (w : ℝ) + 1 with hW
  set E : ℝ := (e : ℝ) with hE
  have hEE : 0 ≤ E * (E - 1) := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [hE, h0]; simp
    · have : (1 : ℝ) ≤ E := by rw [hE]; exact_mod_cast h0
      exact mul_nonneg he0 (by linarith)
  have hEW : E < W := by
    by_contra hc
    push Not at hc
    have h1 : 12 * (E * (E - 1)) ≤ ((m : ℝ) + 1) * (m + 2) * (E * (E - 1)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hEE
    nlinarith
  have hW59 : 59 * (m : ℝ) + 179 < W := by linarith
  have small : ∀ a : ℝ, 0 < a → E + 1 ≤ a * W → 2 * (1 + a) ^ m ≤ m + 2 →
      2 * (W + (E + 1)) ^ m ≤ (m + 2) * W ^ m := by
    intro a ha h1 h2
    calc 2 * (W + (E + 1)) ^ m ≤ 2 * ((1 + a) * W) ^ m := by
          have : W + (E + 1) ≤ (1 + a) * W := by linarith
          have := pow_le_pow_left₀ (by positivity) this m
          linarith
      _ = 2 * (1 + a) ^ m * W ^ m := by rw [mul_pow]; ring
      _ ≤ (m + 2) * W ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
  have key : ∀ a : ℝ, 0 < a → a * W < E + 1 → 2 ≤ a * W →
      (a * W - 1) * (a * W - 2) ≤ E * (E - 1) := by
    intro a _ h1 h2
    nlinarith
  rcases Nat.lt_or_ge m 7 with h7 | h7
  · interval_cases m
    · refine small 0.4142 (by norm_num) ?_ (by norm_num)
      by_contra hc
      have := key 0.4142 (by norm_num) (not_le.mp hc) (by norm_num at hW59 ⊢; linarith)
      norm_num at h hW59 this; nlinarith
    · refine small 0.35 (by norm_num) ?_ (by norm_num)
      by_contra hc
      have := key 0.35 (by norm_num) (not_le.mp hc) (by norm_num at hW59 ⊢; linarith)
      norm_num at h hW59 this; nlinarith
    · refine small 0.3 (by norm_num) ?_ (by norm_num)
      by_contra hc
      have := key 0.3 (by norm_num) (not_le.mp hc) (by norm_num at hW59 ⊢; linarith)
      norm_num at h hW59 this; nlinarith
    · refine small 0.28 (by norm_num) ?_ (by norm_num)
      by_contra hc
      have := key 0.28 (by norm_num) (not_le.mp hc) (by norm_num at hW59 ⊢; linarith)
      norm_num at h hW59 this; nlinarith
    · refine small 0.25 (by norm_num) ?_ (by norm_num)
      by_contra hc
      have := key 0.25 (by norm_num) (not_le.mp hc) (by norm_num at hW59 ⊢; linarith)
      norm_num at h hW59 this; nlinarith
  · have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast h7
    have hm0 : (0 : ℝ) < m := by linarith
    have ha : (m : ℝ) * (3 / (2 * m)) = 3 / 2 := by field_simp
    refine small (3 / (2 * m)) (by positivity) ?_ ?_
    · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      by_contra hc
      push Not at hc
      have h1 : (m : ℝ) ^ 2 * (E * (E - 1)) ≤ ((m : ℝ) + 1) * (m + 2) * (E * (E - 1)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hEE
      have h2 : (3 * W - 2 * m) * (3 * W - 4 * m) ≤ (2 * m * E) * (2 * m * E - 2 * m) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      nlinarith
    · have h1 : (1 + 3 / (2 * (m : ℝ))) ^ m ≤ Real.exp (3 / 2) := by
        calc (1 + 3 / (2 * (m : ℝ))) ^ m ≤ Real.exp (3 / (2 * m)) ^ m :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (3 / (2 * (m : ℝ)))]) m
          _ = Real.exp (3 / 2) := by rw [← Real.exp_natCast_mul, ha]
      have h2 : Real.exp (3 / 2) ≤ 9 / 2 := by
        have h3 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num
        have h4 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
        refine le_of_sq_le_sq ?_ (by norm_num)
        rw [h3]; exact h4.trans (by norm_num)
      linarith

/-- As long as rank `k - 2` has not been worth taking, rank `k` is. -/
lemma ratio_le {m M : ℕ} (hm : 2 ≤ m) (hM : 119 * m + 358 ≤ M) : ∀ e w, w + e = M →
    (∀ e' w', w' + e' = M → 1 ≤ e' → e' < e → ¬ Turn m w' e') →
    2 * rise m (w + e) ≤ (m + 2) * rise m w := by
  intro e
  induction e with
  | zero =>
    intro w _ _
    rw [Nat.add_zero]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [rise_pos m w]
  | succ e ih =>
    intro w hw hT
    have h1 := ih (w + 1) (by omega) fun e' w' h1 h2 h3 ↦ hT e' w' h1 h2 (by omega)
    have h2 : ((m : ℝ) + 1) * (m + 2) * (e * (e - 1)) < 2 * (((w : ℝ) + 1) * (w + 1 + 1)) := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0
        rw [Nat.cast_zero, zero_mul, mul_zero]
        positivity
      · have := lt_of_not_turn (by omega) h1 (hT e (w + 1) (by omega) h0 (by omega))
        push_cast at this; exact this
    have h3 := pow_ratio hm (by omega) h2
    have h4 := rise_le w (e + 1) m
    have hp : (0 : ℝ) < ((w : ℝ) + 1) ^ m := by positivity
    refine le_of_mul_le_mul_right ?_ hp
    have h5 := mul_le_mul_of_nonneg_right h3 (rise_pos m w).le
    push_cast at h4
    have h6 : (w : ℝ) + (e + 1) + 1 = w + 1 + (e + 1) := by ring
    rw [h6] at h4
    linear_combination 2 * h4 + h5

lemma not_lt_of_large {m e : ℕ} (hm : 2 ≤ m) (he : 3 ≤ e)
    (h : ((m : ℝ) + 1) * (m + 2) * (e * (e - 1)) < 2 * ((1 : ℕ) * ((1 : ℕ) + 1))) : False := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he3 : (3 : ℝ) ≤ e := by exact_mod_cast he
  have h1 : (12 : ℝ) ≤ ((m : ℝ) + 1) * (m + 2) := by nlinarith
  have h2 : (6 : ℝ) ≤ (e : ℝ) * (e - 1) := by nlinarith
  have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
  norm_num at h h3
  linarith

lemma low_zero (m w : ℕ) : (m : ℝ) * ((0 : ℕ) - 2) ≤ 3 * (w + 2) := by
  have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  rw [Nat.cast_zero]
  linarith

/-! ### Ties -/

/-- **Ties are integer points on a curve.** Let `k = m + 3 ≥ 5` and `n ≥ 120 k`. If
`p(k, n + 1) = p(k, n)`, then the equation below has a solution in natural numbers `u` and `d ≥ 2`
with `u + d = n + 1 - k`. Here `n - d` is the first stage, going backwards, at which the item that
is `(k - 2)`-th best so far is as good as going on. -/
theorem bestProb_tie_curve {m n : ℕ} (hm : 2 ≤ m) (hn : 120 * (m + 3) ≤ n)
    (h : bestProb (m + 3) (n + 1) = bestProb (m + 3) n) :
    ∃ u d : ℕ, u + d + m + 2 = n ∧ 2 ≤ d ∧
      ((m : ℤ) * (m + 1) * (m + 2) * d * (d - 1) +
        2 * (u + 1) * ((m + 2) * (u + d) - m * u)) * ((u + 1).ascFactorial m : ℕ) =
      4 * (u + 1) * (u + d) * ((u + d + 1).ascFactorial m : ℕ) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, n = M + m + 2 := ⟨n - m - 2, by omega⟩
  have hM : 119 * m + 358 ≤ M := by omega
  have hex : ∃ e, 1 ≤ e ∧ ∃ w, w + e = M ∧ Turn m w e := by
    by_contra hc
    push Not at hc
    have h1 := ratio_le hm hM (M - 1) 1 (by omega) fun e' w' a b _ ↦ hc e' b w' a
    have h2 := lt_of_not_turn (by omega) h1 (hc (M - 1) (by omega) 1 (by omega))
    exact not_lt_of_large hm (by omega) h2
  obtain ⟨h1, u, hu, hT⟩ := Nat.find_spec hex
  have hmin : ∀ e w, w + e = M → 1 ≤ e → e < Nat.find hex → ¬ Turn m w e :=
    fun e w a b c d ↦ Nat.find_min hex c ⟨b, w, a, d⟩
  set d₁ := Nat.find hex
  have hd2 : 2 ≤ d₁ := by
    by_contra hc
    have hd : d₁ = 1 := by omega
    rw [hd] at hT
    unfold Turn at hT
    rw [lateVal_one] at hT
    have : (0 : ℝ) < 2 * ((u : ℝ) + 1) * (m * rise m u) :=
      mul_pos (by positivity) (mul_pos (by exact_mod_cast (by omega : 0 < m)) (rise_pos _ _))
    push_cast at hT
    linarith
  obtain ⟨d, hd⟩ : ∃ d, d₁ = d + 1 := ⟨d₁ - 1, by omega⟩
  rw [hd] at hT hu hmin hd2
  have hratio : ∀ e w, w + e = M → e < d + 1 → 2 * rise m (w + e) ≤ (m + 2) * rise m w :=
    fun e w a b ↦ ratio_le hm hM e w a fun e' w' a' b' c' ↦ hmin e' w' a' b' (by omega)
  have hlate : ∀ e w, w + e = M → e < d + 1 → Late m w e := by
    intro e w a b
    have r := hratio e w a b
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0
      have hz : lateVal m w 0 = 0 := by
        unfold lateVal; push_cast; rw [Nat.add_zero]; ring
      refine ⟨rank_top r, rank_next hm r, ?_, ?_⟩
      · rw [hz]; simp
      · exact low_zero m w
    · have t := hmin e w a h0 b
      exact ⟨rank_top r, rank_next hm r, (not_le.mp t).le,
        rank_low (lt_of_not_turn (by omega) r t)⟩
  have hu1 : 1 ≤ u := by
    by_contra hc
    have hu0 : u = 0 := by omega
    subst hu0
    have h2 := lt_of_not_turn (by omega) (hratio d 1 (by omega) (by omega))
      (hmin d 1 (by omega) (by omega) (by omega))
    exact not_lt_of_large hm (by omega) h2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- the two neighbouring stages
  have v1 := goOn_late (by omega : 1 ≤ m) (d + 1) u fun e w a b ↦ hlate e w (by omega) b
  have v0 := goOn_late (by omega : 1 ≤ m) d (u + 1) fun e w a b ↦ hlate e w (by omega) (by omega)
  have s1 := stop_third m u (d + 1) hu1
  have s0 := stop_third m (u + 1) d (by omega)
  rw [show u + (d + 1) + m + 2 = M + m + 2 by omega] at v1 s1
  rw [show u + 1 + d + m + 2 = M + m + 2 by omega] at v0 s0
  have hF : 0 < fall (m + 3) (M + m + 2) := fall_pos (by omega)
  have hbefore : stopChance (m + 3) (M + m + 2) (u + 1 + m + 2) (m + 1) <
      goOn (m + 3) (M + m + 2) (u + 1 + m + 2) := by
    have t := not_le.mp (hmin d (u + 1) (by omega) (by omega) (by omega))
    refine lt_of_mul_lt_mul_right ?_
      (mul_pos (mul_pos hF hm0) (by positivity : (0 : ℝ) < 2 * (((u + 1 : ℕ) : ℝ) + 1))).le
    have := mul_lt_mul_of_pos_left t
      (by positivity : (0 : ℝ) < (((u + 1 : ℕ) : ℝ) + m + 2) * (((u + 1 : ℕ) : ℝ) + m + 1))
    linear_combination this + (m : ℝ) * s0 - 2 * (((u + 1 : ℕ) : ℝ) + 1) * v0
  have hafter : ¬ goOn (m + 3) (M + m + 2) (u + m + 2) <
      stopChance (m + 3) (M + m + 2) (u + m + 2) (m + 1) := by
    intro hc
    have hs := (bestProb_succ_lt_iff (k := m + 3) (n := M + m + 2) (by omega) (by omega)).mpr
      ⟨u + 1 + m + 2, m + 1, by omega, by omega, by omega, by
        rw [show u + 1 + m + 2 - 1 = u + m + 2 by omega]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hc) (sub_neg.mpr hbefore)⟩
    exact hs.ne h
  have heq : 2 * ((u : ℝ) + 1) * lateVal m u (d + 1) =
      (m : ℝ) * (m + 1) * (m + 2) * (d + 1 : ℕ) * ((d + 1 : ℕ) - 1) * rise m u := by
    refine le_antisymm hT ?_
    have hj : (0 : ℝ) < ((u : ℝ) + m + 2) * (u + m + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hj
    have := mul_le_mul_of_nonneg_right (not_lt.mp hafter)
      (mul_pos (mul_pos hF hm0) (by positivity : (0 : ℝ) < 2 * ((u : ℝ) + 1))).le
    linear_combination this + 2 * ((u : ℝ) + 1) * v1 - (m : ℝ) * s1
  refine ⟨u, d + 1, by omega, hd2, ?_⟩
  unfold lateVal rise at heq
  have hfin : (((m : ℝ) * (m + 1) * (m + 2) * (d + 1 : ℕ) * ((d + 1 : ℕ) - 1) +
        2 * (u + 1) * ((m + 2) * (u + (d + 1 : ℕ)) - m * u)) * ((u + 1).ascFactorial m : ℕ) : ℝ) =
      4 * (u + 1) * (u + (d + 1 : ℕ)) * ((u + (d + 1) + 1).ascFactorial m : ℕ) := by
    linear_combination -heq
  exact_mod_cast hfin

/-- For `k = 5` the curve is a conic: a tie at `n ≥ 600` gives a solution of the Pell equation
`x² - 5 f² = -4`, whose solutions are Lucas and Fibonacci numbers. -/
theorem bestProb_five_tie {n : ℕ} (hn : 600 ≤ n) (h : bestProb 5 (n + 1) = bestProb 5 n) :
    ∃ f : ℤ, 3 < f ∧ f < n - 1 ∧ (5 * f - 2 * (n - 1)) ^ 2 + 4 = 5 * f ^ 2 := by
  obtain ⟨u, d, h1, h2, h3⟩ := bestProb_tie_curve (m := 2) le_rfl hn h
  have e : ∀ x : ℕ, (((x + 1).ascFactorial 2 : ℕ) : ℤ) = (x + 1) * (x + 2) := by
    intro x; simp [Nat.ascFactorial_succ]; ring
  rw [e, e] at h3
  have hn' : (n : ℤ) = u + d + 4 := by rw [← h1]; push_cast; ring
  have hd : (0 : ℤ) < d := by exact_mod_cast (by omega : 0 < d)
  have hz : (4 * ((u : ℤ) + 1) * d) *
      ((5 * (u + 3) - 2 * ((u : ℤ) + d + 3)) ^ 2 + 4 - 5 * (u + 3) ^ 2) = 0 := by
    push_cast at h3
    linear_combination (-4 : ℤ) * h3
  have h0 : (4 * ((u : ℤ) + 1) * d) ≠ 0 := by positivity
  have h4 := (mul_eq_zero.mp hz).resolve_left h0
  refine ⟨u + 3, ?_, by rw [hn']; linarith, by rw [hn']; linear_combination h4⟩
  by_contra hc
  have hu0 : (u : ℤ) = 0 := by
    have : (0 : ℤ) ≤ u := Int.natCast_nonneg u
    linarith
  rw [hu0] at h4
  have hd6 : (590 : ℤ) ≤ d := by
    have : (600 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  nlinarith

end Secretary.ExactRank
