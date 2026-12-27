import Bins.Peak.First

namespace Bins.Peak
noncomputable section
open Real Finset

variable {s n r d k : ℕ} {a v l T C R e z : ℝ}

lemma u_gap {x : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hav : a + e*a ≤ v) (he : 0 ≤ e) :
    exp (e*a*x) * u a x ≤ u v x := by
  have hx' : 0 ≤ e*a*x := by positivity
  unfold u
  rw [mul_sub, ← exp_add]
  have h1 := exp_le_exp.mpr (show e*a*x + a*x ≤ v*x by
    linarith only [mul_le_mul_of_nonneg_right hav hx])
  linarith only [h1, one_le_exp hx']

/-- Split at log R in units of the exponent being certified. Below the
split, retain the exponential gain in one of the two factors of J². -/
lemma clip_gap (ha : 0 ≤ a) (hv : 0 ≤ v) (hav : a + e*a ≤ v) (he : 0 ≤ e)
    (hz : z ≤ e * log R) (hr : 1 ≤ R) (ht : R ≤ T)
    (he' : e ≤ 1) : Clip a v T (T * exp (-z)) := by
  intro x y hx hy
  let J := u a x * u a y
  let Y := u v x * u v y
  let w := a*x+a*y
  have hj : 0 ≤ J := mul_nonneg (u_nn ha hx) (u_nn ha hy)
  have hr' : 0 < R := by linarith
  have ht' : 0 ≤ T := by linarith
  have h1 : exp (e*w) * J ≤ Y := by
    rw [show e*w = e*a*x + e*a*y by unfold w; ring, exp_add]
    unfold J Y
    rw [mul_mul_mul_comm]
    exact mul_le_mul (u_gap hx ha hav he) (u_gap hy ha hav he)
      (mul_nonneg (exp_pos _).le (u_nn ha hy)) (u_nn hv hx)
  change min (J^2) (T^2) ≤ T * exp (-z) * Y
  rcases le_total w (log R) with h | h
  · have hj' : J ≤ exp w := by
      unfold w
      rw [exp_add]
      exact mul_le_mul (sub_le_self _ zero_le_one) (sub_le_self _ zero_le_one)
        (u_nn ha hy) (exp_pos _).le
    have hjt : J ≤ T * exp (-z) * exp (e*w) := by
      refine hj'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ht (exp_pos _).le) (exp_pos _).le))
      conv_rhs => lhs; lhs; rw [← exp_log hr']
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hz,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr he')]
    refine (min_le_left _ _).trans ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hjt hj).trans (by
      rw [mul_assoc (T*_)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity))
  have hjy : J ≤ exp (-z) * Y := by
    rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (hz.trans (mul_le_mul_of_nonneg_left h he))) hj).trans h1
  rw [mul_assoc, sq, sq]
  rcases le_total J T with ht | ht
  · exact (min_le_left _ _).trans (mul_le_mul ht hjy hj ht')
  exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (ht.trans hjy) ht')

lemma raise_pay (hl : 0 ≤ l) (hv : 0 ≤ v) (hvl : v ≤ d*l) (he' : l ≤ v)
    (hd : 2 ≤ d) (hc : 4 ≤ C) (hdc : (d:ℝ) ≤ C) (he : exp v ≤ C) (hel : exp l ≤ C)
    (hr : 0 < R) (hs : R ≤ s) (g : Groups d k) :
    cost v g / s + clock R (2*C^2*(u v 1/R)) (C^2) s ≤
      6*C^3 / R * loss l g + clock R (2*C^2*(u v 1/R)) (C^2) (s+1) := by
  apply clock_pay hr (sq_nonneg _) hs
  have hc' : 0 ≤ C := by linarith
  have h0 := loss_nn hl g
  have h1 := price hl hd g hr hs (show (0:ℝ) < 1 by norm_num)
  have h2 : cost v g / s ≤ C^2 * ((cost l g + loss l g + u v 1) / s) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((cost_raise hl hv hvl g).trans
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (add_nonneg (pool_nn hl g.size) h0)
        (u_nn hv zero_le_one)))) (by positivity)
    rw [sq]
    exact mul_le_mul hdc he (exp_pos _).le hc'
  rw [div_mul_eq_mul_div, mul_div_assoc, show 6*C^3 = C^2*(6*C) by ring]
  simp only [add_div] at h2
  refine h2.trans ?_
  have h3 : (cost l g / s + loss l g / s + u v 1 / s) ≤
      6*C*(loss l g/R) + 2*(u v 1/R) + (R/(s:ℝ)^2)/2 := by
    have hh : 2+2*exp l + 1 ≤ 6*C := by linarith
    linarith only [h1, div_le_div_of_nonneg_left h0 hr hs,
      div_le_div_of_nonneg_left (u_nn hv zero_le_one) hr hs,
      div_le_div_of_nonneg_right (u_mono he' zero_le_one) hr.le,
      mul_le_mul_of_nonneg_right hh (div_nonneg h0 hr.le),
      div_nonneg hr.le (sq_nonneg (s:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]

end
end Bins.Peak
