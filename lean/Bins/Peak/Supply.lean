import Bins.Peak.Ladder

namespace Bins.Peak
noncomputable section
open Real Finset

variable {n r : ℕ}

def unitLoad (n r : ℕ) := (n:ℝ)/r/8

lemma tiny_quota (r : ℕ) : quota r 20 ≤ (r:ℝ)/1048576 := by
  have h1 : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have h2 : 1048576 ≤ exp 20 := by
    have := pow_le_pow_left₀ (by norm_num) h1 20
    rw [← exp_nat_mul] at this
    norm_num at this
    exact this
  rw [quota,exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2

lemma stock (hr : 0 < r) (hn : 2*r ≤ n) (x : Loads (2*r)) (hx : ∑ i, x i = n)
    (h : pool (seed n (2*r)) x ≤ ((2*r:ℕ):ℝ)/40) :
    quota r 20 ≤ tally (unitLoad n r) x := by
  let a := seed n (2*r)
  let b := unitLoad n r
  have hr' : 0 < (r:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < a := (seed_info (by omega) hn).1
  have e1 : a * b = 1/1024 := by unfold a b seed unitLoad; push_cast; field_simp; norm_num
  have e2 : a * n = r/128 := by unfold a seed; push_cast; field_simp; norm_num
  have step (k : ℕ) : a*k ≤ 1/1024 + 1024*mark b k + u a k/128 := by
    unfold mark
    split
    · unfold u
      linarith only [exp_sq (show 0 ≤ a*k by positivity), sq_nonneg (a*k-256)]
    rename_i h1
    linarith only [e1, mul_le_mul_of_nonneg_left (le_of_not_ge h1) ha.le, u_nn ha.le (Nat.cast_nonneg k)]
  have h1 := sum_le_sum (s := univ) fun i _ => step (x i)
  simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum, div_eq_mul_inv, ← sum_mul] at h1
  have h2 : ∑ i, (x i : ℝ) = n := by exact_mod_cast hx
  rw [h2,e2] at h1
  change pool a x ≤ _ at h
  unfold pool at h
  change _ ≤ tally b x
  unfold tally
  push_cast at h h1
  linarith only [h1,h,tiny_quota r,hr']

end
end Bins.Peak
