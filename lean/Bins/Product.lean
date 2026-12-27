import Bins.Draw

namespace Bins
noncomputable section
open Finset Real

variable {s d k n : ℕ}

/-- Oppositely ordered sequences have nonpositive empirical covariance. -/
lemma opposite (f w : Fin s → ℝ) (ha : ∀ a b, f a ≤ f b → w b ≤ w a) :
    (s : ℝ) * (∑ a, f a * w a) ≤ (∑ a, f a) * ∑ a, w a := by
  have h (a b) : f a * w a + f b * w b ≤ f a * w b + f b * w a := by
    rcases le_total (f a) (f b) with h | h
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ha a b h))]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (ha b a h))]
  have h1 (a) := sum_le_sum (s := univ) (fun b _ => h a b)
  simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul] at h1
  have h2 := sum_le_sum (s := univ) (fun a _ => h1 a)
  simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul] at h2
  linarith only [h2]

/-- Removing a larger value can only reduce the product on the other
coordinates, by interchanging its label with a smaller one. -/
lemma without_step (hs : 0 < s) (hd : d ≤ s) (f : Fin s → ℝ) (hf : ∀ j, 0 ≤ f j)
    (A : Finset (Fin d)) (i : Fin d) (hi : i ∉ A) :
    (s : ℝ) * (distinct hd).E (fun I => f (I i) * ∏ j ∈ A, f (I j)) ≤
      (∑ a, f a) * (distinct hd).E (fun I => ∏ j ∈ A, f (I j)) := by
  let : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
  let G := fun (I : Targets d s) (a : Fin s) =>
    if I i = a then ∏ j ∈ A, f (I j) else 0
  let w := fun a => (distinct hd).E (fun I => G I a)
  have ha (a b) (hab : f a ≤ f b) : w b ≤ w a := by
    have he := (Draw.without (hs := hs) hd).symmetry (Equiv.swap a b) (fun I => G I a)
    unfold w
    rw [← he]
    apply (Law.uniform (Fin d ↪ Fin s)).mono (f := fun I => G I b)
      (g := fun I => G (Equiv.swap a b ∘ I) a)
    intro I
    have hi' : Equiv.swap a b (I i) = a ↔ I i = b :=
      (Equiv.swap a b).injective.eq_iff' (Equiv.swap_apply_right a b)
    simp only [G, Function.comp_apply, hi']
    split
    · rename_i h
      apply prod_le_prod₀ (fun _ _ => hf _)
      intro j hj
      have hne : I j ≠ b := by rw [← h]; exact I.injective.ne (ne_of_mem_of_not_mem hj hi)
      rw [Equiv.swap_apply_def]
      split
      · rename_i hj'
        rw [hj']
        exact hab
      · exact le_rfl
    · exact le_rfl
  have hw := opposite f w ha
  unfold w G at hw
  simp_rw [← Law.scale, ← Law.sum] at hw
  simpa [mul_ite] using hw

lemma chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp x ≤ 1 + (exp 1 - 1) * x := by
  have ht (z : ℝ) : (z-x+1) * exp x ≤ exp z := by
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (z-x)) (exp_pos x).le
    rwa [← exp_add, sub_add_cancel] at hm
  have h1 := mul_le_mul_of_nonneg_left (ht 0) (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left (ht 1) hx
  rw [exp_zero] at h1
  linarith only [h1, h2]

lemma exp_average (hn : 0 < n) (hs : 0 < s) (x : Loads s) (hx : ∑ j, x j ≤ n) :
    (∑ j, exp ((x j : ℝ)/n)) ≤ s * exp ((exp 1 - 1) / s) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs' : (0 : ℝ) < s := by positivity
  have hu (j) : (x j : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by
    exact_mod_cast (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hx)
  refine (sum_le_sum fun j _ => chord (by positivity) (hu j)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  conv_lhs => simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  have h1 := mul_le_of_le_one_right (show 0 ≤ exp 1 - 1 by linarith [add_one_le_exp 1])
    ((div_le_one hn').mpr (show ∑ j, (x j : ℝ) ≤ n by exact_mod_cast hx))
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp ((exp 1 - 1) / s)) hs'.le
  rw [mul_add, mul_div_cancel₀ _ hs'.ne'] at h2
  simp only [sum_const, card_fin, nsmul_eq_mul]
  linarith only [h1,h2]

lemma distinct_exp (hn : 0 < n) (hs : 0 < s) (hd : d ≤ s) (x : Loads s)
    (hx : ∑ j, x j ≤ n) (A : Finset (Fin d)) :
    (distinct hd).E (fun I => ∏ j ∈ A, exp ((x (I j) : ℝ)/n)) ≤
      exp ((exp 1 - 1) / s) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [Law.const]
  | insert i A hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ']
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s by positivity)
    rw [← mul_assoc]
    refine (without_step hs hd (fun a => exp ((x a : ℝ)/n))
      (fun _ => (exp_pos _).le) A i hi).trans ?_
    exact mul_le_mul (exp_average hn hs x hx) ih
      ((distinct hd).nonneg (fun _ => prod_nonneg (fun _ _ => (exp_pos _).le))) (by positivity)

end
end Bins
