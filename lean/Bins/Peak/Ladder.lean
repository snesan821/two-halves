import Bins.Peak.Levels
import Bins.Peak.Stage

namespace Bins.Peak.Aim
noncomputable section
open Real

variable {d s : ℕ} {x : Loads s} {a E : ℝ}

def need (p : Aim d) (i : ℕ) (y : ℝ) := quota p.r (expense d i y)
def risk (p : Aim d) (i : ℕ) (y : ℝ) := i * (d*y) * exp (-p.need i y)

lemma risk_step (p : Aim d) {i t : ℕ} {b y : ℝ} (hb : 0 ≤ b) (hy : b ≤ y)
    (ht : (t:ℝ) ≤ d*y) (h : p.need (i+1) y ≤ p.need i b) :
    t * exp (-p.need (i+1) y) + p.risk i b ≤ p.risk (i+1) y := by
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) d))
    (exp_le_exp.mpr (neg_le_neg h)) (exp_pos _).le
    (mul_nonneg (Nat.cast_nonneg d) (hb.trans hy))
  unfold risk
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) i),
    mul_le_mul_of_nonneg_right ht (exp_pos (-p.need (i+1) y)).le]

lemma build (p : Aim d) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (h : p.Enough a (quota p.r 20) x) (i : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hu : y ≤ tower i) (hv : 1 ≤ p.need i y) (he : 0 ≤ E)
    (next : ∀ {s} (l : Loads s), p.Enough (a*y) (p.need i y) l → p.Can l E) :
    p.Can x (E+p.risk i y) := by
  induction i generalizing E y with
  | zero =>
    rw [tower] at hu
    obtain rfl : y = 1 := le_antisymm hu hy
    simpa [risk] using next x (by simpa [need,expense,rateAt] using h)
  | succ i ih =>
    rcases hy.eq_or_lt with heq | hy'
    · subst y
      have h1 : p.need (i+1) 1 ≤ quota p.r 20 := by
        unfold need expense quota
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (rate_min hd _))) (by positivity)
      refine (next x (by rw [mul_one]; exact h.weaken h1)).weaken (le_add_of_nonneg_right ?_)
      unfold risk
      positivity
    let b := max 1 (log y)
    have hb : 1 ≤ b := le_max_left _ _
    have hb' : b < y := max_lt hy' (by linarith [log_le_sub_one_of_pos (show 0 < y by linarith)])
    have hb0 : 0 ≤ b := by linarith
    have hu' : b ≤ tower i := by
      rw [tower] at hu
      exact max_le (by linarith [tower_ge i, Nat.cast_nonneg (α := ℝ) i])
        ((log_le_iff_le_exp (by linarith : 0 < y)).mpr hu)
    obtain ⟨t,ht,hyt,htb⟩ := choose_hits hd hb hb'
    have hk : 0 ≤ expense d i b :=
      mul_nonneg (by linarith [rate_min hd i]) hb0
    obtain ⟨h1,z,hz,hz',hw,hq⟩ := quotas p.r ht hk
      (hit_price hd ht hb (le_max_right _ _) hy htb)
    have h2 : (t:ℝ) ≤ d*y := by
      linarith only [htb, hb, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) t)]
    refine Can.weaken (ih b hb hu' (hv.trans h1)
      (add_nonneg he (show 0 ≤ t * exp (-p.need (i+1) y) by positivity)) ?_) ?_
    · intro u l hl
      exact p.stage (mul_nonneg ha hb0) he hv t ht hz hz' hw hq hl
        (by rw [mul_div_assoc]; linarith only [mul_le_mul_of_nonneg_left hyt ha]) next
    linarith only [p.risk_step (i := i) hb0 hb'.le h2 h1]

theorem endgame (p : Aim d) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (h : p.Enough a (quota p.r 20) x) (i : ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hu : y ≤ tower i) (hv : 1 ≤ p.need i y) (ht : p.height ≤ a*y) :
    p.Can x (p.risk i y) := by
  rw [← zero_add (p.risk i y)]
  apply p.build hd ha h i y hy hu hv le_rfl
  intro u l hl
  have h0 := zero_lt_one.trans_le hv
  obtain ⟨j,hj⟩ := tally_some (h0.trans_le hl.stock)
  exact p.keep (hl.remaining h0.le) (ht.trans (hj.trans (Nat.cast_le.mpr (le_top l j))))

end
end Bins.Peak.Aim
