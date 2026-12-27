import Bins.Peak.Clipping

namespace Bins.Peak
noncomputable section
open Real

/-- Allow the doubled exponent three times as much log growth. Discounting
the actual squared jump saves two of these three factors in the credit. -/
def triple (a B : ℝ) (ha : 0 ≤ a) (hu : u (2*a) 1 ≤ 3*u a 1) (T : ℝ) :
    Funding a (2*a) T B where
  rate := 3
  initial := u a 1
  credit Q := 3 * (exp (B-3*Q) - exp (-2*Q))
  first := le_rfl
  second := hu
  nonneg Q h := mul_nonneg (by norm_num) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
  step Q q _ _ := by
    refine ⟨exp (-2*(Q+q)),(exp_pos _).le,?_,?_⟩
    · intro x y hx hy
      refine (min_le_left _ _).trans ?_
      rw [mul_pow, sq (exp _), ← exp_add,
        show -(Q+q)+ -(Q+q) = -2*(Q+q) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have h := twice ha (u a x * u a y) x y hx hy
      rwa [min_self,one_mul] at h
    have e1 : exp (B-3*(Q+q))*exp (3*q) = exp (B-3*Q) := by
      rw [← exp_add]; congr 1; ring
    have e2 : exp (-2*(Q+q))*exp (3*q) = exp (-2*Q)*exp q := by
      rw [← exp_add,← exp_add]; congr 1; ring
    have e3 : exp (-2*(Q+q)) = exp (-2*Q)*exp (-2*q) := by
      rw [← exp_add]; congr 1; ring
    have h : 3 ≤ 2*exp q + exp (-2*q) := by
      linarith only [add_one_le_exp q,add_one_le_exp (-2*q)]
    linarith only [e1,e2,e3,mul_le_mul_of_nonneg_left h (exp_pos (-2*Q)).le]

end
end Bins.Peak
