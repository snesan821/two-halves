import Bins.Peak.Adversary

namespace Bins.Peak
noncomputable section
open Real
open scoped Classical

variable {n d r : ℕ} {P : Law Book}

def lowerConstant (d : ℕ) := 32*factor d + 3318*d

lemma lowerError_weight (d : ℕ) (hr : 0 < r) :
    lowerError d r * (1 + log r) ≤ 3318*d := by
  have hr' : 0 < (r:ℝ) := by positivity
  have hl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  let x := log r / 2
  have hx : 0 ≤ x := by unfold x; positivity
  have h1 : log r * exp (-x) * (1+log r) ≤ 18 := by
    rw [exp_neg, ← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (exp_pos _)]
    have ha : log r = 2*x := by unfold x; ring
    linarith only [exp_sq hx,add_one_le_exp x,show log r*(1+log r) = 2*x+4*x^2 by rw [ha]; ring]
  have h2 : 3300*d/(r:ℝ) * (1+log r) ≤ 3300*d := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr']
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hr']) (by positivity)
  change (3300*d/(r:ℝ) + d*log r * exp (-x)) * (1+log r) ≤ _
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)]

lemma lowerError_nn (d : ℕ) (hr : 0 < r) : 0 ≤ lowerError d r :=
  add_nonneg (by positivity) (stageError_nn d hr)

lemma Start.average (h : Start n d P) (hr : 0 < r) (hn : r ≤ n) :
    (n:ℝ)/r ≤ P.E (fun w => w.finalLoad r) ∧
    P.E (fun w => w.finalLoad r) ≤ P.E (fun w => w.peak r) := by
  constructor
  · rw [← Law.const P ((n:ℝ)/r), ← sub_nonpos, ← Law.sub]
    apply h.safe hr hn
    intro w _ hw _ _
    exact sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact_mod_cast hw))
  rw [← sub_nonpos, ← Law.sub]
  apply h.safe hr hn
  exact fun _ _ _ hb _ => sub_nonpos.mpr (Nat.cast_le.mpr hb)

lemma target_nonneg (n d : ℕ) (hr : 0 < r) : 0 ≤ target n d r := by
  have := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  unfold target
  positivity

lemma Start.lower_mean (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n)
    (hp : prob P (fun w => (w.finalLoad r:ℝ) < aimLoad n d r) ≤ lowerError d r) :
    target n d r / lowerConstant d ≤ P.E (fun w => w.finalLoad r) := by
  have hf : 0 < factor d := by linarith [factor_min hd]
  have hc : 0 < lowerConstant d := by unfold lowerConstant; positivity
  have ht := target_nonneg n d hr
  let X := fun w : Book => (w.finalLoad r:ℝ)
  have h1 : target n d r ≤ 32*factor d * P.E X + target n d r * lowerError d r := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp ht))
    unfold prob
    rw [← Law.scale,← Law.scale,← Law.add]
    conv_lhs => rw [← Law.const P (target n d r)]
    apply P.mono
    intro w
    split
    · exact (le_of_eq (mul_one _).symm).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (Nat.cast_nonneg (w.finalLoad r))))
    rename_i hh
    have hh' := (div_le_iff₀ (show 0 < 32*factor d by positivity)).mp (le_of_not_gt hh)
    simpa only [X,mul_zero,add_zero,mul_comm (32*factor d)] using hh'
  have h2 : target n d r * lowerError d r ≤ 3318*d * P.E X := by
    have hl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
    have hu : target n d r ≤ ((n:ℝ)/r) * (1+log r) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)/r)
      exact add_le_add le_rfl (div_le_self hl (one_le_pow₀
        (by exact_mod_cast (show 1 ≤ d by omega))))
    refine (mul_le_mul_of_nonneg_right hu (lowerError_nn d hr)).trans ?_
    have h3 := mul_le_mul_of_nonneg_left (lowerError_weight d hr) (show 0 ≤ (n:ℝ)/r by positivity)
    have h4 : (n:ℝ)/r ≤ P.E X := (h.average hr hn).1
    linarith only [h3,mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) d)]
  rw [div_le_iff₀ hc]
  change _ ≤ P.E X * (32*factor d + 3318*d)
  linarith only [h1,h2]

end
end Bins.Peak
