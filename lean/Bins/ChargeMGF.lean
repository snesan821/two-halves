import Bins.Product

namespace Bins
noncomputable section
open Finset Real

variable {s d k n : ℕ} (x : Loads s) (g : Groups d k)

lemma partial_mass (hx : (∑ j, x j) + k = n) (I : Targets d s) (A : Finset (Fin d)) :
    ∑ j, landOn x g I A j ≤ n := by
  refine le_trans (sum_le_sum (g := land x g I) ?_) ((land_mass x g I).trans hx).le
  intro j _
  exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ A)) _

lemma prefix_fixed (I : Targets d s) (a : Fin s) {i j : Fin d} (hj : j ≤ i) :
    landOn x g (Function.update I i a) (univ.filter (· < j)) =
      landOn x g I (univ.filter (· < j)) := by
  funext b
  unfold landOn
  congr 1
  apply sum_congr rfl
  intro l hl
  rw [Function.update_of_ne (((mem_filter.mp hl).2.trans_le hj).ne)]

lemma iid_exp (hn : 0 < n) (hs : 0 < s) (hx : (∑ j, x j) + k = n)
    (A : Finset (Fin d)) :
    (iid d hs).E (fun I => ∏ j ∈ A, exp (X x g I j / n)) ≤
      exp ((exp 1 - 1) / s) ^ A.card := by
  induction A using Finset.induction_on_max with
  | empty => simp [Law.const]
  | insert i A ha ih =>
    have hi : i ∉ A := fun h => lt_irrefl _ (ha _ h)
    let B := exp ((exp 1 - 1) / s)
    let G := fun (I : Targets d s) => ∏ j ∈ A, exp (X x g I j / n)
    have hstep (I : Targets d s) :
        (∑ a, exp (X x g (Function.update I i a) i / n) * G (Function.update I i a)) ≤
        ((s : ℝ) * B) * G I := by
      have hG (a) : G (Function.update I i a) = G I := by
        apply prod_congr rfl
        intro j hj
        rw [X, prefix_fixed x g I a (ha _ hj).le, Function.update_of_ne (ha _ hj).ne]
        rfl
      simp only [hG, X, prefix_fixed x g I _ le_rfl, Function.update_self, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (exp_average hn hs _ (partial_mass x g hx I _))
        (prod_nonneg (fun _ _ => (exp_pos _).le))
    rw [card_insert_of_notMem hi, pow_succ']
    simp only [prod_insert hi]
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s by positivity)
    rw [resample hs i]
    have hq := (iid d hs).mono hstep
    rw [Law.scale] at hq
    refine hq.trans ?_
    rw [mul_comm _ (s : ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by positivity)

lemma distinct_charge (I : Fin d ↪ Fin s) (i : Fin d) : X x g I i = x (I i) := by
  unfold X landOn
  have he : ∑ j ∈ univ.filter (· < i), (if I j = I i then g.size j else 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    exact ite_eq_right (I.injective.ne (mem_filter.mp hj).2.ne)
  rw [he, add_zero]

theorem charge_mgf (hn : 0 < n) (hx : (∑ j, x j) + k = n)
    {hs : 0 < s} {p : Law (Targets d s)} (hp : Draw d hs p) :
    p.E (fun I => exp (charge x g I / n)) ≤ exp ((exp 1 - 1) * d / s) := by
  have he (I) : exp (charge x g I / n) = ∏ j, exp (X x g I j / n) := by
    simp only [charge, ← exp_sum, div_eq_mul_inv, sum_mul]
  have hr : exp ((exp 1 - 1) * d / s) = exp ((exp 1 - 1) / s) ^ (univ : Finset (Fin d)).card := by
    rw [card_fin, ← exp_nat_mul]
    congr 1
    ring
  simp only [he, hr]
  cases hp with
  | independent => exact iid_exp x g hn hs hx univ
  | without hd =>
    let : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
    have eq : (distinct hd).E (fun I => ∏ j, exp (X x g I j / n)) =
        (distinct hd).E (fun I => ∏ j, exp ((x (I j) : ℝ) / n)) := by
      change (Law.uniform (Fin d ↪ Fin s)).E (fun I => ∏ j, exp (X x g I j / n)) =
        (Law.uniform (Fin d ↪ Fin s)).E (fun I => ∏ j, exp ((x (I j) : ℝ) / n))
      simp only [distinct_charge]
    rw [eq]
    exact distinct_exp hn hs hd _ (by omega) _

#print axioms charge_mgf
end
end Bins
