import Bins.Peak.Tower

namespace Bins.Peak
noncomputable section
open Real
variable {d i t : ℕ} {x y K H R : ℝ}

def fee (d : ℕ) := log (128*d) + 2
def rateAt (d i : ℕ) := (20+2*fee d)*(d:ℝ)^i - 2*fee d
def expense (d i : ℕ) (x : ℝ) := rateAt d i * x
def quota (r : ℕ) (K : ℝ) := (r:ℝ)*exp (-K)

lemma fee_min (hd : 2 ≤ d) : 2 ≤ fee d := by
  have h : 1 ≤ (128:ℝ)*d := by linarith [show 2 ≤ (d:ℝ) by exact_mod_cast hd]
  unfold fee
  linarith [log_nonneg h]

lemma rate_min (hd : 2 ≤ d) (i : ℕ) : 20 ≤ rateAt d i := by
  have h := one_le_pow₀ (show 1 ≤ (d:ℝ) by exact_mod_cast (show 1 ≤ d by omega)) (n := i)
  unfold rateAt
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 20+2*fee d by linarith [fee_min hd])]

lemma rate_next (hd : 2 ≤ d) (i : ℕ) :
    d*(rateAt d i + fee d) ≤ rateAt d (i+1) := by
  unfold rateAt
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ (d:ℝ) by exact_mod_cast hd)
    (show 0 ≤ fee d by linarith [fee_min hd])]

lemma choose_hits (hd : 2 ≤ d) (hx : 1 ≤ x) (hxy : x < y) :
    ∃ t : ℕ, 0 < t ∧ y ≤ x+t*(x/d) ∧ ((t:ℝ)+1)*x ≤ d*y := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have hx' : 0 < x := by linarith
  let z := d*(y-x)/x
  have hz : 0 < z := div_pos (mul_pos hd0 (sub_pos.mpr hxy)) hx'
  let t := ⌈z⌉₊
  have h1 : d*(y-x) ≤ t*x := (div_le_iff₀ hx').mp (Nat.le_ceil z)
  have h2 : ((t:ℝ)-1)*x < d*(y-x) :=
    (lt_div_iff₀ hx').mp (by change (t:ℝ)-1 < z; linarith [show (t:ℝ) < z+1 from Nat.ceil_lt_add_one hz.le])
  refine ⟨t, by exact_mod_cast hz.trans_le (Nat.le_ceil z),?_,?_⟩
  · rw [← sub_le_iff_le_add', ← mul_div_assoc, le_div_iff₀ hd0]
    linarith only [h1]
  linarith only [h2,mul_le_mul_of_nonneg_right hd' hx'.le]

lemma hit_price (hd : 2 ≤ d) (ht : 0 < t) (hx : 1 ≤ x) (hlog : log y ≤ x)
    (hy : 1 ≤ y) (htx : ((t:ℝ)+1)*x ≤ d*y) :
    ((t:ℝ)+1)*expense d i x + t*log (128*t) + log 2 ≤ expense d (i+1) y := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have ht' : (t:ℝ) ≤ d*y := by
    linarith only [htx,hx,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) t)]
  have h1 := log_le_log (by positivity : 0 < (128:ℝ)*t)
    (show 128*(t:ℝ) ≤ 128*d*y by linarith)
  rw [log_mul (show (128:ℝ)*d ≠ 0 by positivity) hy'.ne'] at h1
  have hf : 2 ≤ fee d := fee_min hd
  have h2 : log (128*t) ≤ fee d*x := by
    unfold fee at *
    linarith only [h1,hlog,mul_le_mul_of_nonneg_right hx (show 0 ≤ log (128*d) by linarith),hx]
  have h3 : log 2 ≤ fee d*x := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_right hf hx'.le]
  unfold expense
  linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) t),h3,
    mul_le_mul_of_nonneg_right (rate_next hd i) hy'.le,
    mul_le_mul_of_nonneg_right htx (show 0 ≤ rateAt d i + fee d by linarith [rate_min hd i])]

lemma quotas (r : ℕ) (ht : 0 < t) (hk : 0 ≤ K)
    (hh : ((t:ℝ)+1)*K + t*log (128*t) + log 2 ≤ H) :
    quota r H ≤ quota r K ∧ ∃ z : ℝ, 0 < z ∧ 128*t*z ≤ 1 ∧ 128*t*r*z ≤ quota r K ∧
      quota r H ≤ quota r K / 2 * z^t := by
  let z := exp (-(K+log (128*t)))
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have h1 : 128*t*z = exp (-K) := by
    unfold z
    rw [neg_add,exp_add,exp_neg (log _),exp_log (by positivity)]
    field_simp
  have h2 : K ≤ H := by
    linarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hk,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (log_nonneg
        (show 1 ≤ (128:ℝ)*t by linarith)),log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h2)) (Nat.cast_nonneg r),
    z, exp_pos _, h1.le.trans (exp_le_one_iff.mpr (by linarith)),?_,?_⟩
  · unfold quota
    linarith only [congrArg (fun u : ℝ => (r:ℝ)*u) h1]
  have h3 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -H ≤ -K + (t*(-(K+log (128*t))) + -log 2) by linarith only [hh])) (Nat.cast_nonneg (α := ℝ) r)
  rw [exp_add,exp_add,exp_nat_mul,exp_neg (log _),exp_log (by norm_num)] at h3
  unfold quota z
  linarith only [h3]

end
end Bins.Peak
