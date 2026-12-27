import Bins.ChargeMGF
import Bins.Game

namespace Bins
noncomputable section
open Real

variable {n d s : ℕ} {P : Law Trace}

abbrev rate (d : ℕ) := (exp 1 - 1) * d
def clock (t : ℝ) := log t - 1/t

lemma rate_nonneg (d : ℕ) : 0 ≤ rate d :=
  mul_nonneg (by linarith [add_one_le_exp 1]) (Nat.cast_nonneg _)

lemma clock_step {t : ℝ} (ht : 0 < t) : clock t + 1/t ≤ clock (t+1) := by
  have h1 := log_le_sub_one_of_pos (show 0 < t/(t+1) by positivity)
  rw [log_div ht.ne' (by positivity)] at h1
  have h2 : t/(t+1) + 1/(t+1) = 1 := by field_simp
  unfold clock
  linarith only [h1,h2]

def test (n d : ℕ) (t a _v : ℝ) :=
  exp (4 * d * a + c*t/(L*n) + rate d * clock t)

lemma rescale (hn : 0 < n) (hd : 2 ≤ d) (x : Loads s) (m : ℕ) :
    4 * d * D n d x m = (F x + h * m)/(L*n) := by
  have := L_pos
  have : 0 < d := by omega
  unfold D
  field_simp

theorem test_valid (hn : 0 < n) (hd : 2 ≤ d) : DuringPlay n d (test n d) := by
  intro s hs p x _ hx b g hp m
  have hs' : (0 : ℝ) < s := by positivity
  have hL := L_pos
  obtain ⟨hm,hf,_⟩ := remove_bin x b
  let u := survivors x b
  let T := 4*d*D n d x m + c*((s : ℝ)+1)/(L*n) + rate d * clock s
  have hstep (I) :
      test n d s (D n d (land u g I) (m+x b)) (V n (land u g I)) ≤
      exp T * exp (charge u g I / n) := by
    unfold test T
    rw [← exp_add, exp_le_exp, rescale hn hd, rescale hn hd, Nat.cast_add]
    have hh := deterministic_charge u g I hd
    change f (x b) + F u = F x at hf
    field_simp
    linarith only [hh, hf]
  refine (p.mono hstep).trans ?_
  rw [Law.scale]
  have he := charge_mgf u g hn (by unfold u; rw [add_comm, hm, hx]) hp
  refine (mul_le_mul_of_nonneg_left he (exp_pos T).le).trans ?_
  change exp T * exp (rate d / s) ≤ _
  rw [← exp_add, test, exp_le_exp]
  unfold T
  rw [div_eq_mul_one_div (rate d)]
  linarith only [mul_le_mul_of_nonneg_left (clock_step hs') (rate_nonneg d)]

/-- The exponential tail with its exact constants, with one exceptional
event for all horizons. -/
theorem exact_crossing (hn : 0 < n) (hd : 2 ≤ d) (x : Loads n)
    (hx : ∑ i, x i = n) (hp : From d x P) (z : ℝ) :
    prob P (Ever (fun r m => F x + c * n + L*n *
      (rate d * (1 + log ((n : ℝ)/r)) + z) < h * m) n) ≤ exp (-z) := by
  have hL := L_pos
  have hN : 0 < L*n := by positivity
  let A := (F x + c*n)/(L*n) + rate d * log n
  have hit {r : ℕ} (hr : 0 < r) (_ : r ≤ n) (u : Loads r) (m : ℕ)
      (hh : F x + c*n + L*n * (rate d * (1 + log ((n : ℝ)/r)) + z) < h * m) :
      exp (A + z) ≤ test n d r (D n d u m) (V n u) := by
    rw [log_div (by positivity) (by positivity)] at hh
    have hu : (F x + c*n)/(L*n) + (rate d * (1 + (log n - log r)) + z)
        < h*m/(L*n) := by
      field_simp
      linarith only [hh]
    have hv : h*m/(L*n) ≤ (F u + h*m)/(L*n) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (F_nonneg u)) hN.le
    have h1 := mul_le_of_le_one_right (rate_nonneg d)
      ((div_le_one (by positivity : (0:ℝ) < r)).mpr (by exact_mod_cast hr : (1:ℝ) ≤ r))
    have h2 := div_nonneg (mul_nonneg c_pos.le (Nat.cast_nonneg (α := ℝ) r)) hN.le
    rw [test, exp_le_exp, rescale hn hd]
    unfold A clock
    linarith only [hu,hv,h1,h2]
  unfold From at hp
  have hc := hp.crossing (H := test n d) (K := exp (A+z)) hd hn le_rfl (by simpa using hx)
    (Or.inr ⟨rfl, test_valid hn hd⟩) (fun _ _ _ _ _ => (exp_pos _).le)
    (fun r m => F x + c*n + L*n * (rate d * (1 + log ((n : ℝ)/r)) + z) < h*m)
    (fun hr => hit hr)
  apply le_of_mul_le_mul_left _ (exp_pos (A+z))
  refine hc.trans ?_
  rw [← exp_add, add_neg_cancel_right, Nat.cast_zero, add_zero, test, exp_le_exp, rescale hn hd]
  unfold A clock
  simp only [Nat.cast_zero, mul_zero, add_zero, add_div]
  linarith only [mul_nonneg (rate_nonneg d) (show (0:ℝ) ≤ 1/n by positivity)]

end
end Bins
