import Bins.Game

namespace Bins.Peak
noncomputable section
open Real Finset

variable {s k d : ℕ} {a b : ℝ}

def u (a x : ℝ) := exp (a*x) - 1
def pool (a : ℝ) (x : Loads s) := ∑ i, u a (x i)
def cost (a : ℝ) (g : Groups d k) := pool a g.size
def loss (a : ℝ) (g : Groups d k) := u a k - cost a g

@[simp] lemma u_zero (a : ℝ) : u a 0 = 0 := by simp [u]

lemma u_add (a x y : ℝ) : u a (x+y) = u a x + u a y + u a x * u a y := by
  unfold u
  rw [mul_add, exp_add]
  ring

lemma u_nn (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ u a x :=
  sub_nonneg.mpr (one_le_exp (mul_nonneg ha hx))

lemma u_mono (hab : a ≤ b) {x : ℝ} (hx : 0 ≤ x) : u a x ≤ u b x :=
  sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hx)) le_rfl

lemma u_inc (ha : 0 ≤ a) {x y : ℝ} (h : x ≤ y) : u a x ≤ u a y :=
  sub_le_sub (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)) le_rfl

lemma pool_nn (ha : 0 ≤ a) (x : Loads s) : 0 ≤ pool a x :=
  sum_nonneg fun _ _ => u_nn ha (Nat.cast_nonneg _)

lemma cost_mono (hab : a ≤ b) (g : Groups d k) : cost a g ≤ cost b g :=
  by unfold cost pool; exact sum_le_sum fun i _ => u_mono hab (Nat.cast_nonneg (g.size i))

lemma superadd (ha : 0 ≤ a) (x : Loads s) (A : Finset (Fin s)) :
    ∑ i ∈ A, u a (x i) ≤ u a (∑ i ∈ A, (x i : ℝ)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [sum_insert hi, sum_insert hi, u_add]
    exact (add_le_add le_rfl ih).trans (le_add_of_nonneg_right
      (mul_nonneg (u_nn ha (by positivity)) (u_nn ha (by positivity))))

lemma loss_nn (ha : 0 ≤ a) (g : Groups d k) : 0 ≤ loss a g :=
  sub_nonneg.mpr (by simpa only [g.mass, cost, pool] using superadd ha g.size univ)

lemma pool_remove (a : ℝ) (x : Loads (s+1)) (i : Fin (s+1)) :
    pool a x = u a (x i) + pool a (survivors x i) :=
  Fin.sum_univ_succAbove (fun j => u a (x j)) i

def jump (a : ℝ) (x : Loads s) (g : Groups d k) (I : Targets d s) :=
  ∑ i, u a (g.size i) * u a (X x g I i)

lemma jump_nn (ha : 0 ≤ a) (x : Loads s) (g : Groups d k) (I : Targets d s) :
    0 ≤ jump a x g I :=
  sum_nonneg fun _ _ => mul_nonneg (u_nn ha (Nat.cast_nonneg _)) (u_nn ha (Nat.cast_nonneg _))

lemma pool_land (a : ℝ) (x : Loads s) (g : Groups d k) (I : Targets d s) :
    pool a (land x g I) = pool a x + cost a g + jump a x g I := by
  have h := increments x g I (u a)
  simp_rw [u_add, show ∀ v w : ℝ, v + w + v * w - v = w + w * v by intros; ring] at h
  unfold pool cost jump
  unfold pool
  rw [sum_add_distrib] at h
  linarith only [h]

lemma pool_put (a : ℝ) (x : Loads s) (i : Fin s) :
    pool a (put x i) = pool a x + u a 1 + u a 1 * u a (x i) := by
  have h := put_change x i (u a)
  rw [u_add] at h
  unfold pool
  linarith only [h]

end
end Bins.Peak
