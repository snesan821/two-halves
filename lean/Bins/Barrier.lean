import Bins.Step

namespace Bins
noncomputable section
open Real

def Z (B t a : ℝ) := a + 12 * log t - B
def excess (B t a : ℝ) := max (exp (Z B t a) - 1) 0
def W (B t a v : ℝ) := t^2 * (excess B t a ^ 2 + 8 * v)

lemma W_nonneg (B t a : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ W B t a v := by
  unfold W
  positivity

variable {α : Type} {p : Law α} {t a v : ℝ} {a' v' : α → ℝ}

/-- One step of the exponential estimate. The clock pays for the mean. -/
lemma exp_step (B : ℝ) {b y : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y ∧ y ≤ 2 ∧ 4 * (b - a) ≤ y) :
    (t + 12) * exp (Z B t b) ≤ t * exp (Z B (t+1) a) * (1+y) := by
  have hu : exp (b-a) ≤ 1+y := by
    refine (exp_le_exp.mpr (show b-a ≤ y/4 by linarith [hy.2.2])).trans ?_
    refine (exp_bound_div_one_sub_of_interval (by linarith [hy.1])
      (by linarith [hy.2.1])).trans ?_
    apply (div_le_iff₀ (by linarith [hy.2.1] : 0 < 1-y/4)).mpr
    nlinarith [hy.1, hy.2.1]
  have hl : t + 12 ≤ t * exp (12 * (log (t+1) - log t)) := by
    have he : exp (12 * (log (t+1) - log t)) = (1 + 1/t)^12 := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, exp_nat_mul, exp_sub,
        exp_log (by positivity), exp_log ht, add_div, div_self ht.ne']
    rw [he]
    have h0 := one_add_mul_le_pow (a := 1/t) (by linarith [show 0 < 1/t by positivity]) 12
    norm_num only [Nat.cast_ofNat] at h0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 ht.le)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ t * exp (Z B (t+1) a)))
  rw [mul_assoc, ← exp_add, mul_assoc, ← exp_add]
  unfold Z
  exact le_of_eq (by ring_nf)

/-- Squaring the *positive part* makes the additive price proportional to
the second moment. A negative pre-truncation value costs nothing. -/
lemma square_step (B : ℝ) {b y : ℝ} (ht : 0 < t)
    (hy : 0 ≤ y ∧ y ≤ 2 ∧ 4 * (b - a) ≤ y) :
    let q := excess B (t+1) a
    (t+12)^2 * excess B t b ^ 2 ≤
      (t*q)^2 - 24*t*q + 144 + t^2 * (6*q^2 + 2*q) * y + 2*t^2 * y^2 := by
  intro q
  have hq : 0 ≤ q := le_max_right _ _
  have hr : exp (Z B (t+1) a) ≤ q + 1 := sub_le_iff_le_add.mp (le_max_left _ _)
  have hi := exp_step B ht hy
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr ht.le)
    (show 0 ≤ 1 + y by linarith [hy.1])
  let z := t*q + t*(q+1)*y - 12
  have hu : (t+12)^2 * excess B t b ^ 2 ≤ z^2 := by
    rw [← mul_pow]
    unfold excess
    rcases le_total (exp (Z B t b) - 1) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h0]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h0)
      (show _ ≤ z by unfold z; linarith only [hi, hj]) 2
  have hh : (q+1)^2 * y^2 ≤ 4*q^2*y + 2*y^2 := by
    have h1 := mul_le_mul_of_nonneg_right (sq_nonneg (q-1)) (sq_nonneg y)
    have h2 := mul_le_mul_of_nonneg_left (show y^2 ≤ 2*y by nlinarith [hy.1, hy.2.1])
      (sq_nonneg q)
    linarith only [h1,h2]
  have h3 : 0 ≤ t*(q+1)*y := mul_nonneg (by positivity) hy.1
  unfold z at hu
  linarith only [hu, h3, mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

lemma Step.excess_bound (hstep : Step p t a v a' v') (B : ℝ) (hv : 0 ≤ v) :
    t^2 * p.E (fun i => excess B t (a' i) ^ 2) ≤
      (t+1)^2 * excess B (t+1) a ^ 2 + 160 + 16*t*v := by
  obtain ⟨y, hy, he, he2⟩ := hstep.increment
  have ht := hstep.pos
  let q := excess B (t+1) a
  have hq : 0 ≤ q := le_max_right _ _
  have hm := p.mono (fun i => square_step B ht (hy i))
  change p.E _ ≤ p.E (fun i =>
    (t*q)^2 - 24*t*q + 144 + t^2 * (6*q^2 + 2*q) * y i + 2*t^2 * y i^2) at hm
  rw [Law.scale, Law.add, Law.add, Law.const, Law.scale, Law.scale] at hm
  have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ t*(6*q^2 + 2*q))
  have h3 : (t+12)^2 * p.E (fun i => excess B t (a' i)^2) ≤
      (t+12)^2 * q^2 + 160 + 16*t*v := by
    linarith only [hm, h1, he2, sq_nonneg q, mul_nonneg ht.le hq]
  change _ ≤ (t+1)^2 * q^2 + 160 + 16*t*v
  rcases le_total (p.E (fun i => excess B t (a' i)^2)) (q^2) with hl | hl
  · nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg t),
      mul_nonneg ht.le hv, mul_nonneg ht.le (sq_nonneg q), sq_nonneg q]
  · have hu := mul_le_mul_of_nonneg_left hl (show 0 ≤ 24*t + 144 by positivity)
    linarith only [hu, h3, mul_nonneg ht.le (sq_nonneg q), sq_nonneg q]

theorem Step.quadratic (hstep : Step p t a v a' v') (B : ℝ) (hv : 0 ≤ v) :
    p.E (fun i => W B t (a' i) (v' i)) ≤ W B (t+1) a v + 288 := by
  unfold W
  rw [Law.scale, Law.add, Law.scale]
  linarith only [hstep.excess_bound B hv, hstep.drift, hv]

end
end Bins
