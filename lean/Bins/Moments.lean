import Bins.Draw

namespace Bins
noncomputable section
open Finset

variable {s d k n : ℕ} {hs : 0 < s} {p : Law (Targets d s)}
  (x : Loads s) (g : Groups d k)

def extra (I : Targets d s) (i : Fin d) : ℝ :=
  ∑ j ∈ univ.filter (· < i), (g.size j : ℝ) * (if I j = I i then 1 else 0)

lemma X_eq (I : Targets d s) (i : Fin d) :
    X x g I i = x (I i) + extra g I i := by
  simp [X, landOn, extra, mul_ite]

lemma extra_bounds (I : Targets d s) (i : Fin d) :
    0 ≤ extra g I i ∧ extra g I i ≤ k := by
  constructor
  · exact sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (by split <;> norm_num)
  refine le_trans ?_ g.mass.le
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.filter (· < i))
    (fun j => Nat.cast_nonneg (α := ℝ) (g.size j)))
  exact sum_le_sum fun j _ => by split <;> simp

lemma extra_mean (hp : Draw d hs p) (i : Fin d) :
    p.E (fun I => extra g I i) * s ≤ k := by
  unfold extra
  rw [Law.sum, sum_mul]
  refine le_trans ?_ g.mass.le
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.filter (· < i))
    (fun j => Nat.cast_nonneg (α := ℝ) (g.size j)))
  apply sum_le_sum
  intro j hj
  rw [Law.scale, mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hp.collision (mem_filter.mp hj).2.ne)

variable (hx : (∑ j, x j) + k = n)

include hx in
lemma X_cap (I : Targets d s) (i : Fin d) : X x g I i ≤ n := by
  have hu := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ (I i))
  rw [X_eq]
  exact (add_le_add (Nat.cast_le.mpr hu) (extra_bounds g I i).2).trans (by exact_mod_cast hx.le)

include hx in
lemma X_mean (hp : Draw d hs p) (i : Fin d) : p.E (fun I => X x g I i) * s ≤ n := by
  simp only [X_eq, Law.add, add_mul, hp.marginal i (fun j => (x j : ℝ))]
  exact (add_le_add le_rfl (extra_mean g hp i)).trans (by exact_mod_cast hx.le)

lemma X_second (hp : Draw d hs p) (i : Fin d) :
    p.E (fun I => (X x g I i)^2) * s ≤ 2 * (S x + (k : ℝ)^2) := by
  have h (I : Targets d s) : (X x g I i)^2 ≤
      2 * ((x (I i) : ℝ)^2 + k * extra g I i) := by
    rw [X_eq]
    obtain ⟨hl, hu⟩ := extra_bounds g I i
    nlinarith [sq_nonneg ((x (I i) : ℝ) - extra g I i)]
  refine (mul_le_mul_of_nonneg_right (p.mono h) (Nat.cast_nonneg _)).trans ?_
  rw [Law.scale, Law.add, Law.scale, mul_assoc, add_mul, mul_assoc,
    hp.marginal i (fun j => (x j : ℝ)^2)]
  unfold S
  linarith only [mul_le_mul_of_nonneg_left (extra_mean g hp i) (Nat.cast_nonneg (α := ℝ) k)]

/-- Average of the d pre-arrival loads in a deletion. -/
def U (I : Targets d s) := charge x g I / d

/-- Raw moment bounds for a step with s destinations. V is the previous
sum of squares, V' the random new one. -/
structure Moments {α : Type} (p : Law α) (s n : ℕ) (V : ℝ) (V' u : α → ℝ) : Prop where
  cap (i) : 0 ≤ u i ∧ u i ≤ n
  first : p.E u * s ≤ n
  second : p.E (fun i => (u i)^2) * s ≤ 2 * V
  drift : p.E V' ≤ V + 4 * ((n : ℝ) / s)^2

include hx in
theorem round_moments (hsn : s ≤ n) (hd : 2 ≤ d) (hp : Draw d hs p) :
    Moments p s n (S x + (k : ℝ)^2) (fun I => S (land x g I)) (U x g) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  constructor
  · intro I
    constructor
    · exact div_nonneg (sum_nonneg fun i _ => Nat.cast_nonneg _) hd'.le
    apply (div_le_iff₀ hd').mpr
    simpa [charge, mul_comm] using sum_le_sum (s := univ) (fun i _ => X_cap x g hx I i)
  · have he (I) : U x g I = (d : ℝ)⁻¹ * ∑ i, X x g I i := by
      simp [U, charge, div_eq_mul_inv, mul_comm]
    change p.E (fun I => U x g I) * s ≤ n
    simp only [he, Law.scale, Law.sum, mul_assoc, sum_mul]
    apply (inv_mul_le_iff₀ hd').mpr
    simpa using sum_le_sum (s := univ) (fun i _ => X_mean x g hx hp i)
  · have hu (I) : U x g I ^ 2 ≤ (d : ℝ)⁻¹ * ∑ i, X x g I i ^ 2 := by
      have ha := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (X x g I)
      simp at ha
      rw [U, div_pow, div_le_iff₀ (by positivity)]
      unfold charge
      convert ha using 1
      field_simp
    refine (mul_le_mul_of_nonneg_right (p.mono hu) hs'.le).trans ?_
    rw [Law.scale, Law.sum, mul_assoc, sum_mul, inv_mul_le_iff₀ hd']
    simpa using sum_le_sum (s := univ) (fun i _ => X_second x g hp i)
  · have hw (I) : S (land x g I) =
        S x + ((∑ i, (g.size i : ℝ)^2) + 2 * ∑ i, (g.size i : ℝ) * X x g I i) := by
      linarith only [square_update x g I]
    have hm : (∑ i, (g.size i : ℝ) * p.E (fun I => X x g I i)) ≤
        k * ((n : ℝ) / s) := by
      refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hs').mpr (X_mean x g hx hp i)) (Nat.cast_nonneg (g.size i)))) ?_
      rw [← sum_mul, g.mass]
    have hn : (1 : ℝ) ≤ (n : ℝ)/s := (one_le_div hs').mpr (by exact_mod_cast hsn)
    simp only [hw, Law.add, Law.const, Law.scale, Law.sum]
    nlinarith only [hm, g.squares hd, sq_nonneg ((k : ℝ) - 3 * ((n : ℝ)/s)), hn]

end
end Bins
