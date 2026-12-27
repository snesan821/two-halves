import Bins.Peak.Supply
import Bins.Peak.Upper

namespace Bins.Peak
noncomputable section
open Real Finset

def factor (d : ℕ) := 20 + 2*fee d
def aimLoad (n d r : ℕ) := target n d r / (32*factor d)
def heightUnits (d r : ℕ) := log r / (2*factor d*(d:ℝ)^star r)
def stageError (d r : ℕ) := d*log r * exp (-(log r/2))
def lowerError (d r : ℕ) := 3300*(d:ℝ)/r + stageError d r

variable {d r : ℕ}

lemma factor_min (hd : 2 ≤ d) : 20 ≤ factor d := by unfold factor; linarith [fee_min hd]

lemma heights (n : ℕ) (hd : 2 ≤ d) (hr : 0 < r) :
    aimLoad n d r ≤ unitLoad n r * max 1 (heightUnits d r) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hf : 0 < factor d := by linarith [factor_min hd]
  have e : aimLoad n d r = unitLoad n r * (1/(4*factor d) + heightUnits d r / 2) := by
    unfold aimLoad unitLoad target heightUnits
    field_simp
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold unitLoad; positivity)
  have h : 1/(4*factor d) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [factor_min hd]
  linarith only [h, le_max_left (1:ℝ) (heightUnits d r),le_max_right (1:ℝ) (heightUnits d r)]

lemma index_le (hd : 2 ≤ d) (i : ℕ) : (i:ℝ)+1 ≤ (d:ℝ)^i := by
  have h := one_add_mul_le_pow (a := (d:ℝ)-1)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) i
  rw [add_sub_cancel] at h
  linarith only [h, mul_le_mul_of_nonneg_left (show 2 ≤ (d:ℝ) by exact_mod_cast hd)
    (Nat.cast_nonneg (α := ℝ) i)]

lemma stageError_nn (d : ℕ) (hr : 0 < r) : 0 ≤ stageError d r := by
  have := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  unfold stageError
  positivity

lemma affordable (hd : 2 ≤ d) (hr : 0 < r) :
    let i := star r
    let y := heightUnits d r
    y ≤ tower i ∧ (i:ℝ)*y ≤ log r ∧
    exp (log r/2) ≤ quota r (expense d i y) := by
  intro i y
  have hl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  have hf : 0 < factor d := by linarith [factor_min hd]
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hy : 0 ≤ y := by unfold y heightUnits; positivity
  have h1 : 2*factor d*(d:ℝ)^i*y = log r := by unfold y heightUnits i; field_simp
  have h2 : (i:ℝ)+1 ≤ 2*factor d*(d:ℝ)^i := (index_le hd _).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [factor_min hd]))
  have h3 := mul_le_mul_of_nonneg_right h2 hy
  refine ⟨le_trans ?_ (star_upper r),by linarith only [h1,h3,hy],?_⟩
  · linarith only [h1,h3,log_le_sub_one_of_pos (show 0 < (r:ℝ) by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hy]
  have h4 : expense d i y ≤ log r/2 := by
    unfold expense rateAt
    unfold factor at h1
    linarith only [h1, mul_nonneg (show 0 ≤ fee d by linarith [fee_min hd]) hy]
  unfold quota
  conv_rhs => lhs; rw [← exp_log (by positivity : 0 < (r:ℝ))]
  rw [← exp_add,exp_le_exp]
  linarith only [h4]

lemma Aim.from_supply (p : Aim d) (hd : 2 ≤ d) (hn : 2*p.r ≤ p.n)
    (ht : p.height = aimLoad p.n d p.r) (x : Loads (2*p.r)) (hx : ∑ i, x i = p.n)
    (h : pool (seed p.n (2*p.r)) x ≤ ((2*p.r:ℕ):ℝ)/40) :
    p.Can x (stageError d p.r) := by
  have hr := p.hr
  have hr' : 0 < (p.r:ℝ) := by positivity
  have ha : 0 ≤ unitLoad p.n p.r := by unfold unitLoad; positivity
  have hs : p.Enough (unitLoad p.n p.r) (quota p.r 20) x :=
    ⟨by push_cast; linarith only [tiny_quota p.r,hr'],le_rfl,stock hr hn x hx h⟩
  have hh := ht.le.trans (heights p.n hd hr)
  let i := star p.r
  let y := heightUnits d p.r
  rcases le_total y 1 with hy | hy
  · rw [max_eq_left hy,mul_one] at hh
    obtain ⟨j,hj⟩ := tally_some (lt_of_lt_of_le
      (show 0 < quota p.r 20 by unfold quota; positivity) hs.stock)
    exact (p.keep (by omega) (hh.trans (hj.trans (Nat.cast_le.mpr (le_top x j))))).weaken
      (stageError_nn d hr)
  rw [max_eq_right hy] at hh
  obtain ⟨hu,hi,hv⟩ := affordable hd hr
  have hl := log_nonneg (show 1 ≤ (p.r:ℝ) by exact_mod_cast hr)
  have h1 := one_le_exp (show 0 ≤ log p.r/2 by positivity)
  refine (p.endgame hd ha hs i y hy hu (h1.trans hv) hh).weaken ?_
  have h2 : log p.r/2 ≤ p.need i y := (by linarith only [add_one_le_exp (log p.r/2)] :
    log p.r/2 ≤ exp (log p.r/2)).trans hv
  exact mul_le_mul (by linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) d)])
    (exp_le_exp.mpr (neg_le_neg h2)) (exp_pos _).le (by positivity)

end
end Bins.Peak
