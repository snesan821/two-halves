import Bins.Peak.Strategy

namespace Bins.Peak
noncomputable section
open Real Finset

variable {s d k : ℕ} {b c R C : ℝ}

lemma mark_exp (h : b ≤ c) (k : ℕ) :
    exp (-(mark b k - mark c k)) ≤ 1 - (mark b k - mark c k)/2 := by
  unfold mark
  split <;> split
  · simp
  · rw [sub_zero, exp_neg]
    have h1 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  · exact absurd (h.trans (by assumption)) (by assumption)
  simp

/-- Only one marginal is needed. Every hit in the band contributes a
promotion, even if other groups land at exactly the same target. -/
lemma promotion (x : Loads s) (g : Groups d k) {i : Fin d} {hs : 0 < s}
    {p : Law (Targets d s)} (hp : Draw d hs p)
    (hr : 0 < R) (hu : (s:ℝ) ≤ 2*R)
    (h : b ≤ c) (hi : c ≤ b + g.size i) (hc : 0 ≤ C)
    (hb : C ≤ tally b x) (hy : tally c x ≤ C/2) :
    p.E (fun I => exp (-tally c (land x g I))) ≤ exp (-tally c x - C/(8*R)) := by
  let f := fun j => mark b (x j) - mark c (x j)
  have h1 := hp.marginal i f
  unfold f at h1
  rw [sum_sub_distrib] at h1
  change p.E (fun I => f (I i)) * s = tally b x - tally c x at h1
  have h2 : C/(8*R) ≤ (1/2)*p.E (fun I => f (I i)) := by
    have h3 : 0 ≤ p.E (fun I => f (I i)) :=
      nonneg_of_mul_nonneg_left (by linarith only [h1,hb,hy,hc]) (by positivity : (0:ℝ) < s)
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu h3,h1,hb,hy]
  have h3 (I : Targets d s) :
      exp (-tally c (land x g I)) ≤ exp (-tally c x) * (1 - (1/2)*f (I i)) := by
    refine le_trans (exp_le_exp.mpr (neg_le_neg (gain x g I hi))) ?_
    rw [neg_add,exp_add]
    exact mul_le_mul_of_nonneg_left (by
      unfold f
      rw [one_div, inv_mul_eq_div]
      exact mark_exp h _) (exp_pos _).le
  refine (p.mono h3).trans ?_
  rw [Law.scale, Law.sub, Law.const, Law.scale, sub_eq_add_neg (-tally c x), exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h2,add_one_le_exp (-(C/(8*R)))])
    (exp_pos _).le

end
end Bins.Peak
