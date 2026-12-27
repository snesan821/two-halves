import Bins.Peak.Shield

namespace Bins.Peak
noncomputable section
open Real Finset

variable {a v T K : ℝ} {s d k : ℕ}

/-- A condition on just two nonnegative loads, sufficient for an entire round. -/
def Clip (a v T K : ℝ) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
  min ((u a x * u a y)^2) (T^2) ≤ K * (u v x * u v y)

lemma twice (ha : 0 ≤ a) (T : ℝ) : Clip a (2*a) T 1 := by
  have h (x : ℝ) (hx : 0 ≤ x) : u a x ^ 2 ≤ u (2*a) x := by
    unfold u
    rw [mul_assoc, two_mul, exp_add]
    linarith only [one_le_exp (mul_nonneg ha hx)]
  intro x y hx hy
  rw [one_mul, mul_pow]
  exact (min_le_left _ _).trans (mul_le_mul (h x hx) (h y hy)
    (sq_nonneg _) (u_nn (by positivity) hx))

def ScaledClip (a v T K w : ℝ) := ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
  min ((w*(u a x * u a y))^2) (T^2) ≤ K * (u v x * u v y)

lemma clip_jump {w : ℝ} (hd : 1 ≤ d) (hc : ScaledClip a v T K w)
    (x : Loads s) (g : Groups d k) (I : Targets d s) :
    min ((w*jump a x g I) ^ 2) (T^2) ≤ (d*K) * jump v x g I := by
  let J := fun i => w * (u a (g.size i) * u a (X x g I i))
  let f := fun i => min (J i ^ 2) (T^2)
  have hf (i) : 0 ≤ f i := le_min (sq_nonneg _) (sq_nonneg _)
  have h := sum_le_sum (s := univ) fun i _ =>
    hc _ _ (Nat.cast_nonneg (g.size i)) (Nat.cast_nonneg (landOn x g I (univ.filter (· < i)) (I i)))
  rw [← mul_sum] at h
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [jump, mul_sum]
  change min ((∑ i, J i)^2) (T^2) ≤ d * ∑ i, f i
  by_cases hh : ∀ i, J i ^ 2 ≤ T^2
  · have e (i) : f i = J i ^ 2 := min_eq_left (hh i)
    simp_rw [e]
    refine (min_le_left _ _).trans ?_
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) J
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have hi' : T^2 = f i := (min_eq_right hi.le).symm
  refine (min_le_right _ _).trans (hi'.le.trans ?_)
  exact (single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)).trans
    (le_mul_of_one_le_left (sum_nonneg fun j _ => hf j) (by exact_mod_cast hd))

/-- The mean growth rate, the charge per placement and the remaining
credit for conditional second moments, as a function of log growth spent. -/
structure Funding (a v T B : ℝ) where
  rate : ℝ
  initial : ℝ
  credit : ℝ → ℝ
  first : u a 1 ≤ initial
  second : u v 1 ≤ rate*initial
  nonneg : ∀ Q, Q ≤ B → 0 ≤ credit Q
  step : ∀ Q q, 0 ≤ Q → 0 ≤ q → ∃ K, 0 ≤ K ∧
    ScaledClip a v T K (exp (-(Q+q))) ∧
    (credit (Q+q)+K)*exp (rate*q) ≤ credit Q+K

variable {B : ℝ}

def flatRate (hav : a ≤ v) (hk : 0 ≤ K) (hc : Clip a v T K) (B : ℝ) :
    Funding a v T B where
  rate := 1
  initial := u v 1
  credit Q := K * (exp (B-Q)-1)
  first := u_mono hav zero_le_one
  second := by simp
  nonneg Q hq := mul_nonneg hk (sub_nonneg.mpr (one_le_exp (sub_nonneg.mpr hq)))
  step Q q hQ hq := by
    refine ⟨K,hk,?_,?_⟩
    · intro x y hx hy
      have h1 := exp_le_one_iff.mpr (show -(Q+q) ≤ 0 by linarith)
      rw [mul_pow]
      exact (min_le_min (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (exp_pos _).le h1)) le_rfl).trans (hc x y hx hy)
    have h1 : exp (B-(Q+q))*exp q = exp (B-Q) := by rw [← exp_add]; congr 1; ring
    rw [one_mul]
    linarith only [congrArg (K * ·) h1]

lemma put_mean (ha : 0 ≤ a) [NeZero s] (x : Loads s) {G : ℝ} (hg : pool a x ≤ G) :
    G + (Law.uniform (Fin s)).E (fun i => u a 1 * u a (x i)) ≤ exp (u a 1/s) * G := by
  have h0 := u_nn ha zero_le_one
  have h1 := (pool_nn ha x).trans hg
  rw [Law.scale]
  change G + u a 1 * (pool a x / (Fintype.card (Fin s) : ℝ)) ≤ _
  rw [Fintype.card_fin, ← mul_div_assoc, mul_comm (u a 1), mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ u a 1 / s by positivity),
    mul_le_mul_of_nonneg_right (add_one_le_exp (u a 1/s)) h1]

end
end Bins.Peak
