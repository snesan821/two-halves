import Bins.Peak.Energy

namespace Bins.Peak
noncomputable section
open Real Finset

/-- Capped square. The tangent at the predictable, pre-landing value
absorbs the linear term even when an arrival would cross the cap. -/
def cap (b t y : ℝ) := min (max (y-b) 0 ^ 2) (t^2)

lemma cap_nn (b t y : ℝ) : 0 ≤ cap b t y :=
  le_min (sq_nonneg _) (sq_nonneg _)

lemma cap_hit {b t y : ℝ} (ht : 0 ≤ t) (h : b + t ≤ y) : cap b t y = t^2 :=
  min_eq_right (pow_le_pow_left₀ ht (le_max_of_le_left (by linarith)) 2)

lemma cap_step {b t x y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y) :
    cap b t (x + z) ≤ max (x-b) 0 ^ 2 + 2 * max (x-b) 0 * z + min (y^2) (t^2) := by
  have hm : 0 ≤ max (x-b) 0 := le_max_right _ _
  rcases le_total (y^2) (t^2) with h | h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    have h1 : max (x + z - b) 0 ≤ max (x-b) 0 + z :=
      max_le (by linarith [le_max_left (x-b) 0]) (by positivity)
    linarith only [pow_le_pow_left₀ (le_max_right _ _) h1 2, pow_le_pow_left₀ hz hzy 2]
  rw [min_eq_right h]
  exact (min_le_right _ _).trans (le_add_of_nonneg_left (by positivity))

variable {α : Type} {p : Law α}

lemma cap_mean {b t x w : ℝ} {z y : α → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hzy : ∀ i, z i ≤ y i)
    (hm : x + p.E z ≤ w) :
    p.E (fun i => cap b t (x + z i)) ≤
      cap b t w + p.E (fun i => min (y i ^ 2) (t^2)) := by
  unfold cap
  rcases le_total (t^2) (max (w-b) 0 ^ 2) with h | h
  · rw [min_eq_right h]
    exact (p.bound fun _ => min_le_right _ _).trans (le_add_of_nonneg_right
      (p.nonneg fun _ => le_min (sq_nonneg _) (sq_nonneg _)))
  rw [min_eq_left h]
  refine (p.mono (fun i => cap_step (b := b) (t := t) (x := x) (hz i) (hzy i))).trans ?_
  rw [Law.add, Law.add, Law.const, Law.scale]
  refine add_le_add ?_ le_rfl
  rcases le_total (x-b) 0 with hx | hx
  · rw [max_eq_right hx]
    simp
  rw [max_eq_left hx]
  have hw : 0 ≤ w-b := by linarith [p.nonneg hz]
  rw [max_eq_left hw]
  linarith only [mul_le_mul_of_nonneg_left hm hx, sq_nonneg (w-x)]

/-- W pays for future fluctuations, priced at the higher exponent. -/
def shield (b T W Q G H : ℝ) := cap b T (exp (-Q) * G) + W * H

lemma shield_nn {b T W Q G H : ℝ} (hw : 0 ≤ W) (hh : 0 ≤ H) :
    0 ≤ shield b T W Q G H := add_nonneg (cap_nn ..) (mul_nonneg hw hh)

lemma shield_step {b T K W W' Q q v G H : ℝ} {J Y : α → ℝ}
    (hk : 0 ≤ K) (hw : 0 ≤ W) (hh : 0 ≤ H)
    (pay : (W'+K)*exp v ≤ W+K) (hj : ∀ i, 0 ≤ J i) (hy : ∀ i, 0 ≤ Y i)
    (hc : ∀ i, min ((exp (-(Q+q))*J i)^2) (T^2) ≤ K*Y i)
    (hm : G + p.E J ≤ exp q * G) (hn : H + p.E Y ≤ exp v * H) :
    p.E (fun i => shield b T W' (Q+q) (G+J i) (H+Y i)) ≤ shield b T W Q G H := by
  have hm' := mul_le_mul_of_nonneg_left hm (exp_pos (-(Q+q))).le
  rw [← mul_assoc, ← exp_add, show -(Q+q)+q = -Q by ring, mul_add] at hm'
  have hn' : (W'+K) * (H+p.E Y) ≤ (W+K)*H := by
    rcases le_total 0 (W'+K) with h | h
    · refine (mul_le_mul_of_nonneg_left hn h).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right pay hh
    exact (mul_nonpos_of_nonpos_of_nonneg h (add_nonneg hh (p.nonneg hy))).trans (by positivity)
  have h1 := cap_mean (p := p) (b := b) (t := T)
    (z := fun i => exp (-(Q+q)) * J i)
    (fun i => mul_nonneg (exp_pos _).le (hj i)) (fun _ => le_rfl)
    (by rw [Law.scale]; exact hm' : exp (-(Q+q)) * G + _ ≤ exp (-Q) * G)
  have h2 := p.mono hc
  rw [Law.scale] at h2
  unfold shield
  simp only [mul_add (exp (-(Q+q))) G, Law.add, Law.scale, Law.const]
  linarith only [h1,h2,hn']

end
end Bins.Peak
