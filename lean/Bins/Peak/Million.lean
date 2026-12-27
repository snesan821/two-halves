import Bins.Peak.First
import Bins.Peak.HalfClock
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bins.Peak
noncomputable section
open Real

private lemma ball_cost : u (17/200) 1 ≤ 89/1000 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 17/3200) (by norm_num)
  rw [u,mul_one,sub_le_iff_le_add,show (17:ℝ)/200 = (↑(16:ℕ):ℝ)*(17/3200) by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h 16).trans (by norm_num)

private lemma double_cost : u (2*(17/200)) 1 ≤ 186/1000 := by
  have h := ball_cost
  rw [u,mul_one,sub_le_iff_le_add] at h
  rw [u,mul_one,two_mul,exp_add,← sq,sub_le_iff_le_add]
  exact (pow_le_pow_left₀ (exp_pos _).le h 2).trans (by norm_num)

private lemma multiplier : exp (221/200) ≤ 76/25 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 21/800) (by norm_num)
  rw [show (221:ℝ)/200 = 1 + (↑(4:ℕ):ℝ)*(21/800) by norm_num,exp_add,exp_nat_mul]
  exact (mul_le_mul exp_one_lt_d9.le (pow_le_pow_left₀ (exp_pos _).le h 4)
    (by positivity) (by norm_num)).trans (by norm_num)

private lemma cutoff : 340000 ≤ exp (17/200*150) := by
  have h := add_one_le_exp (3/128)
  rw [show (17:ℝ)/200*150 = (↑(12:ℕ):ℝ)*1 + (↑(32:ℕ):ℝ)*(3/128) by norm_num,
    exp_add,exp_nat_mul,exp_nat_mul]
  exact le_trans (by norm_num) (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 12)
    (pow_le_pow_left₀ (by norm_num) h 32) (by norm_num) (by positivity))

variable {n r : ℕ} {P : Law Book}

theorem Start.half_two (h : Start n 2 P) (hr : 1000 ≤ r) (hn : n = 2*r) :
    prob P (fun w => (8/25:ℝ)*n < w.fund r (17/200)) ≤ 8900/n := by
  have hr' : 1000 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hn' : (n:ℝ) = 2*r := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let a := (17:ℝ)/200
  let T := (2:ℝ)/125*n
  have ha : 0 ≤ a := by unfold a; norm_num
  have hu : u (2*a) 1 ≤ 3*u a 1 := by
    have h1 := u_lower a 1
    unfold a at *
    linarith only [h1,double_cost]
  let f := triple a (221/200) ha hu T
  have h1 : exp (221/200)*(n*u a 1 + T) ≤ (8/25:ℝ)*n := by
    have ht : 0 ≤ T := by unfold T; positivity
    refine (mul_le_mul multiplier (add_le_add
      (mul_le_mul_of_nonneg_left ball_cost hn0.le) (le_refl T))
      (add_nonneg (mul_nonneg hn0.le (u_nn ha zero_le_one)) ht) (by norm_num)).trans ?_
    unfold T
    linarith only [hn0]
  have ac : Account 2 n r a a (2*a) (47/100*r) T (221/200) (4/(3*r)) (halfClock r) f :=
    ⟨by decide, by omega, ha,ha,by linarith,by unfold T; positivity,by positivity,
      fun _ => h1.trans (by unfold a; linarith only [hn']),
      fun _ hs => halfClock_nn hr0 (by exact_mod_cast hs),
      fun hs g => half_pay ha ball_cost hr' (by exact_mod_cast hs) g⟩
  have hc := h.cross ac (by omega) (by positivity) (half_budget hr0 hn' ball_cost)
  apply le_of_mul_le_mul_left _ (show 0 < T^2 by unfold T; positivity)
  refine (mul_le_mul_of_nonneg_left (sub_event fun w hw =>
    ⟨Or.inl rfl,h1.trans_lt hw⟩) (sq_nonneg _)).trans (hc.trans ?_)
  have h2 : f.credit 0 ≤ 153/25 := by
    simp only [f,triple,mul_zero,sub_zero,exp_zero]
    linarith only [multiplier]
  have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_left double_cost hn0.le)
    (mul_nonneg hn0.le (u_nn (show 0 ≤ 2*a by positivity) zero_le_one)) (by norm_num)
  rw [mul_assoc (↑(2:ℕ):ℝ)]
  refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) 2)).trans ?_
  unfold T
  push_cast
  field_simp
  norm_num

/-- Covers both a decimal million and 2^20. The event includes all loads
up to and including half deletion, including bins no longer alive. -/
theorem Start.million (h : Start n 2 P) (hn : n = 2*r)
    (hl : 1000000 ≤ n) (hu : n ≤ 1048576) :
    prob P (fun w => 150 ≤ w.peak r) ≤ 89/10000 := by
  have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hl
  refine le_trans (h.sub_safe (show 0 < r by omega) (by omega) ?_)
    ((h.half_two (by omega) hn).trans ?_)
  · intro w hw ht
    have h1 := u_inc (by norm_num : (0:ℝ) ≤ 17/200)
      (show (150:ℝ) ≤ w.peak r by exact_mod_cast ht)
    refine lt_of_lt_of_le ?_ (h1.trans (hw _ (by norm_num)))
    unfold u
    linarith only [cutoff,show (n:ℝ) ≤ 1048576 by exact_mod_cast hu]
  rw [div_le_iff₀ (by linarith : 0 < (n:ℝ))]
  linarith only [hn']

end
end Bins.Peak
