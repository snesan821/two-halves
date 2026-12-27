import Bins.Peak.Batch

namespace Bins.Peak.Aim
noncomputable section
open Real

variable {d s : ℕ} {E a b B C V z : ℝ} {x : Loads s}

lemma batches (p : Aim d) (ha : 0 ≤ a) (he : 0 ≤ E)
    (hv : 0 < V) (hz : 0 < z) (hz' : z ≤ 1/2) (m : ℕ)
    (hm : 16*p.r*z ≤ m) (t : ℕ) (hc : C ≤ B) (hq : V ≤ C*z^t)
    (h : p.Enough a (B+t*m) x) (hx : C ≤ tally b x)
    (next : ∀ {s} (x : Loads s), p.Enough a B x →
      V ≤ tally (b+t*(a/d)) x → p.Can x E) :
    p.Can x (E+t*exp (-V)) := by
  induction t generalizing s b C with
  | zero =>
    simp only [pow_zero,mul_one] at hq
    simp only [Nat.cast_zero,zero_mul,add_zero] at h next ⊢
    exact next x h (hq.trans hx)
  | succ t ih =>
    have h0 : 0 < C := pos_of_mul_pos_left (hv.trans_le hq) (by positivity)
    rw [pow_succ',← mul_assoc] at hq
    have h1 : V ≤ C*z := hq.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hz.le (by linarith)))
    have h2 : B+((t+1:ℕ):ℝ)*m = B+t*m+(m:ℝ) := by push_cast; ring
    rw [h2] at h
    have hb : C ≤ B+t*m := hc.trans (le_add_of_nonneg_right (by positivity))
    have h3 : C*z ≤ C/2 := by linarith only [mul_le_mul_of_nonneg_left hz' h0.le]
    have h4 : m * (C/(8*p.r)) ≥ 2*(C*z) := by
      have hr : 0 < (p.r:ℝ) := by exact_mod_cast p.hr
      rw [← mul_div_assoc,ge_iff_le,le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hm h0.le]
    have cont {s} (y : Loads s) (hy : p.Enough a (B+t*m) y)
        (hcy : C*z ≤ tally (b+a/d) y) : p.Can y (E+t*exp (-V)) := by
      apply ih (h3.trans (by linarith)) hq hy hcy
      intro u l hu hh
      apply next l hu
      rw [Nat.cast_succ,show b+((t:ℝ)+1)*(a/d) = b+a/d+t*(a/d) by ring]
      exact hh
    have hh := p.batch ha rfl h0 hb h3 (by positivity) (fun y => cont y) m h hx
    apply hh.weaken
    have hp : p.penalty (b+a/d) C (C*z) m x ≤ exp (-V) :=
      exp_le_exp.mpr (by linarith only [h1,h4,tally_nn (b+a/d) x])
    rw [Nat.cast_succ]
    linarith only [hp]

/-- Turn W source bins into V bins t hits taller. Reserve half the supply
for future stages and use at most half for the t batches together. -/
lemma stage (p : Aim d) (ha : 0 ≤ a) (he : 0 ≤ E) {W : ℝ}
    (hv : 1 ≤ V) (t : ℕ) (ht : 0 < t) (hz : 0 < z)
    (hz' : 128*t*z ≤ 1) (hw : 128*t*p.r*z ≤ W) (hq : V ≤ W/2*z^t)
    (h : p.Enough a W x) (hy : b ≤ a+t*(a/d))
    (next : ∀ {s} (x : Loads s), p.Enough b V x → p.Can x E) :
    p.Can x (E+t*exp (-V)) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h0 : 0 < W := by
    have hh := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hv.trans hq)) (by positivity)
    linarith
  have h1 : z ≤ 1/2 := by
    linarith only [hz',mul_le_mul_of_nonneg_right ht' hz.le]
  have h2 : V ≤ W/2*z := hq.trans (mul_le_mul_of_nonneg_left
    (by simpa using pow_le_pow_of_le_one hz.le (by linarith : z ≤ 1) ht) (by positivity))
  have h3 : V ≤ W/2 := h2.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h4 : 8*t ≤ W := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ (t:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (t:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hz' h0.le, h0]
  let m := ⌊W/(2*t)⌋₊
  have hm : (m:ℝ)*(2*t) ≤ W ∧ W < ((m:ℝ)+1)*(2*t) :=
    ⟨(le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)),
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)⟩
  have hm' : 16*p.r*z ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < t)
    linarith only [hm.2,hw,h4,h0]
  refine p.batches ha he (by linarith : 0 < V) hz h1 m hm' t le_rfl hq
    (h.weaken (by linarith only [hm.1])) ((by linarith : W/2 ≤ W).trans h.stock) ?_
  intro u y hy' hv'
  have h5 := hy'.weaken h3
  exact next y ⟨h5.room,h5.size,hv'.trans (tally_lo hy y)⟩

end
end Bins.Peak.Aim
