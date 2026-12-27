import Bins.Peak.Pair
import Bins.Peak.Triple

namespace Bins.Peak
noncomputable section
open Real

variable {s k : ℕ} {R a : ℝ}

def halfClock (R : ℝ) (s : ℕ) :=
  (13/500 * (s/R-1) + 1137/500 * (1-R/s))/3

lemma halfClock_nn (hr : 0 < R) (hs : R ≤ s) : 0 ≤ halfClock R s := by
  have h1 := (one_le_div hr).mpr hs
  have h2 := (div_le_one (hr.trans_le hs)).mpr hs
  unfold halfClock
  linarith

lemma tick {S : ℝ} (hs : 1000 ≤ S) (hr : 0 < R) :
    227/100*(R/S)^2 ≤ 1137/500*R*(R/S - R/(S+1)) := by
  have h : 0 < S := by linarith
  rw [div_sub_div _ _ h.ne' (by positivity)]
  field_simp
  linarith only [hs]

lemma half_pay (ha : 0 ≤ a) (he : u a 1 ≤ 89/1000) (hr : 1000 ≤ R)
    (hs : R ≤ s) (g : Groups 2 k) :
    ∃ q, cost a g / s ≤ q ∧ cost (2*a) g / s ≤ 3*q ∧
      q + halfClock R s ≤ 4/(3*R) * loss a g + halfClock R (s+1) := by
  have h : 0 < R := by linarith
  obtain ⟨h1,h2⟩ := pair_price ha he g (div_nonneg h.le (Nat.cast_nonneg s))
    ((div_le_one (h.trans_le hs)).mpr hs)
  let F := 4*loss a g + 227/100*(R/s)^2 + 13/500
  refine ⟨F/(3*R), ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    unfold F
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [h1]
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    unfold F
    simp only [div_eq_mul_inv] at h2 ⊢
    linarith only [h2]
  apply le_of_mul_le_mul_left _ (show 0 < 3*R by positivity)
  unfold halfClock F
  rw [Nat.cast_succ]
  have h3 : R * ((s:ℝ)/R) = s := by field_simp
  have h4 : R * (((s:ℝ)+1)/R) = (s:ℝ)+1 := by field_simp
  rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_add,← mul_assoc,
    mul_div_cancel₀ _ (by positivity)]
  linarith only [tick (hr.trans hs) h,h3,h4]

lemma half_budget (hr : 0 < R) (e : (s:ℝ) = 2*R) (he : u a 1 ≤ 89/1000) :
    4/(3*R) * (47/100*R) + halfClock R s + u a 1 ≤ 221/200 := by
  unfold halfClock
  rw [e,show (2:ℝ)*R/R = 2 by field_simp,show R/(2*R) = 1/2 by field_simp,
    show 4/(3*R) * (47/100*R) = 47/75 by field_simp; norm_num]
  linarith

end
end Bins.Peak
