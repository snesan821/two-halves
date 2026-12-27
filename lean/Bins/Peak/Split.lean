import Bins.Peak.Energy

namespace Bins.Peak
noncomputable section
open Finset Real
variable {s d k : ℕ} {a v : ℝ}

lemma pair_sum (ha : 0 ≤ a) (x : Loads s) (A : Finset (Fin s)) :
    (∑ i ∈ A, u a (x i))^2 ≤ (∑ i ∈ A, u a (x i)^2) +
      2 * (u a (∑ i ∈ A, (x i : ℝ)) - ∑ i ∈ A, u a (x i)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi, u_add]
    linarith only [ih, mul_le_mul_of_nonneg_left (superadd ha x A)
      (u_nn ha (Nat.cast_nonneg (x i)))]

lemma cost_sq (ha : 0 ≤ a) (hd : 2 ≤ d) (g : Groups d k) :
    cost a g ^ 2 ≤ u a 1 * cost a g + (2 + 2 * exp a) * loss a g := by
  let A := cost a g
  have h1 := pair_sum ha g.size univ
  rw [g.mass] at h1
  have hi (i : Fin d) : u a (g.size i) ≤ u a 1 + exp a * (A - u a (g.size i)) := by
    let := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨j,hj⟩ := exists_ne i
    have h2 : u a (g.size i) + u a (g.size j) ≤ A := by
      rw [← sum_pair (f := fun t => u a (g.size t)) (Ne.symm hj)]
      exact sum_le_univ_sum_of_nonneg fun _ => u_nn ha (Nat.cast_nonneg _)
    refine (u_inc ha (show (g.size i : ℝ) ≤ g.size j + (1:ℝ) by exact_mod_cast g.even i j)).trans ?_
    rw [u_add]
    have e : u a 1 = exp a - 1 := by simp [u]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left h2 (exp_pos a).le]
  have h2 := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hi i) (u_nn ha (Nat.cast_nonneg (g.size i)))
  simp only [add_mul, mul_assoc, sub_mul, ← sq, sum_add_distrib, ← mul_sum,
    sum_sub_distrib] at h2
  change A ^ 2 ≤ _ + 2 * (u a k - A) at h1
  change (∑ i, u a (g.size i) ^ 2) ≤ u a 1 * A + exp a * (A * A - _) at h2
  change A^2 ≤ u a 1 * A + (2 + 2 * exp a) * (u a k - A)
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h1 (exp_pos a).le]

lemma u_upper {z : ℝ} (x : ℝ) : u z x ≤ z*x*exp (z*x) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(z*x))) (exp_pos (z*x)).le
  rw [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] at h
  unfold u
  linarith

lemma u_lower (z x : ℝ) : z*x ≤ u z x := by
  unfold u
  linarith only [add_one_le_exp (z*x)]

/-- The exponent can grow by exactly d despite integer rounding. -/
lemma cost_raise (ha : 0 ≤ a) (hv : 0 ≤ v) (hva : v ≤ d*a) (g : Groups d k) :
    cost v g ≤ d * exp v * (cost a g + loss a g + u v 1) := by
  have step (i : Fin d) : u v (g.size i) ≤ exp v * (u a k + u v 1) := by
    have h : d * g.size i ≤ k + d := by
      simpa [sum_add_distrib, g.total] using sum_le_sum (s := univ) (fun j _ => g.even i j)
    have hm : v * (g.size i : ℝ) ≤ a*k + v := by
      by_cases hi : (g.size i : ℝ) ≤ 1
      · nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hc : (d : ℝ) * g.size i ≤ k + (d : ℝ) := by exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_right hva (show 0 ≤ (g.size i : ℝ) - 1 by linarith),
        mul_le_mul_of_nonneg_left hc ha]
    have h1 := le_mul_of_one_le_left (u_nn hv zero_le_one) (one_le_exp hv)
    unfold u at *
    rw [mul_one] at h1 ⊢
    have h2 := exp_le_exp.mpr hm
    rw [exp_add] at h2
    linarith only [h1,h2]
  have h := sum_le_sum (s := univ) fun i _ => step i
  simp only [sum_const, card_fin, nsmul_eq_mul] at h
  unfold loss
  rw [add_sub_cancel, mul_assoc]
  exact h

lemma price (ha : 0 ≤ a) (hd : 2 ≤ d) (g : Groups d k)
    {R S t : ℝ} (hr : 0 < R) (hs : R ≤ S) (ht : 0 < t) :
    cost a g / S ≤ u a 1 / R + (2 + 2 * exp a) * t * (loss a g / R) +
      (R / S^2) / (4*t) := by
  have hs' : 0 < S := hr.trans_le hs
  have hu := u_nn ha zero_le_one
  have h0 := loss_nn ha g
  have hw : cost a g ≤ u a 1 + (2 + 2 * exp a) * (t*S/R) * loss a g + R / (4*t*S) := by
    by_cases h : cost a g ≤ u a 1
    · exact h.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    have h1 : (cost a g - u a 1)^2 ≤ (2 + 2 * exp a) * loss a g := by
      nlinarith only [cost_sq ha hd g, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hu]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2*t*S)^2 by positivity)
    field_simp
    linarith only [h2, sq_nonneg (2*t*S*(cost a g - u a 1) - R)]
  refine (div_le_div_of_nonneg_right hw hs'.le).trans ?_
  rw [add_div, add_div]
  refine add_le_add (add_le_add (div_le_div_of_nonneg_left hu hr hs) ?_) ?_
  · exact le_of_eq (by field_simp)
  · exact le_of_eq (by field_simp)

end
end Bins.Peak
