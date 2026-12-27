import Bins.Peak.Energy

namespace Bins.Peak
noncomputable section
open Finset Real

variable {s d k : ℕ} {a : ℝ} {hs : 0 < s} (x : Loads s) (g : Groups d k)

lemma grow {A B c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c)
    {y : ℝ} (hy : y ≤ exp B * A) :
    y + c + (c / s) * y ≤ exp (c / s + B) * (A + c) := by
  have h1 : 0 ≤ c / s := by positivity
  have h2 := mul_le_mul_of_nonneg_left hy (show 0 ≤ c/s + 1 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (add_one_le_exp (c/s))
    (show 0 ≤ exp B * A by positivity)
  have h4 := le_mul_of_one_le_left hc (one_le_exp (add_nonneg h1 hB))
  rw [exp_add] at h4 ⊢
  linarith only [h2,h3,h4]

lemma iid_pool (ha : 0 ≤ a) (hs : 0 < s) (A : Finset (Fin d)) :
    let c := ∑ i ∈ A, u a (g.size i)
    (iid d hs).E (fun I => pool a (landOn x g I A)) ≤ exp (c/s) * (pool a x + c) := by
  induction A using Finset.induction_on with
  | empty => simp [pool, landOn, Law.const]
  | insert i A hi ih =>
    let p := iid d hs
    let v := u a (g.size i)
    let y := fun I => pool a (landOn x g I A)
    have hpos : (0:ℝ) < s := by positivity
    have step (I : Targets d s) (b : Fin s) :
        pool a (landOn x g (Function.update I i b) (insert i A)) =
        y I + v + v * u a (landOn x g I A b) := by
      have eq (j : Fin s) : landOn x g (Function.update I i b) (insert i A) j =
          landOn x g I A j + if b = j then g.size i else 0 := by
        unfold landOn
        rw [sum_insert hi, Function.update_self,
          sum_congr (s₁ := A) (s₂ := A) (f := fun l =>
            if Function.update I i b l = j then g.size l else 0)
            (g := fun l => if I l = j then g.size l else 0) rfl
            (fun l hl => by rw [Function.update_of_ne (show l ≠ i from ne_of_mem_of_not_mem hl hi)])]
        omega
      suffices pool a (landOn x g (Function.update I i b) (insert i A)) - y I =
          v + v * u a (landOn x g I A b) by linarith
      unfold y pool
      rw [← sum_sub_distrib, sum_eq_single b]
      · simp [eq, u_add, v]; ring
      · intro j _ hj
        simp [eq, Ne.symm hj]
      · simp
    have he : p.E (fun I => pool a (landOn x g I (insert i A))) =
        p.E y + v + (v/s) * p.E y := by
      apply mul_right_cancel₀ hpos.ne'
      unfold p
      rw [resample hs i]
      simp only [step, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul,
        ← mul_sum, Law.add, Law.scale, Law.const]
      change (s : ℝ) * (iid d hs).E y + s * v + v * (iid d hs).E y = _
      field_simp
    dsimp only
    rw [show iid d hs = p from rfl, he, sum_insert hi, add_div, add_comm v, ← add_assoc]
    exact grow (add_nonneg (pool_nn ha x) (sum_nonneg fun _ _ => u_nn ha (by positivity)))
      (div_nonneg (sum_nonneg fun _ _ => u_nn ha (by positivity)) (by positivity))
      (u_nn ha (by positivity)) ih

lemma distinct_pool (ha : 0 ≤ a) (hs : 0 < s) (hd : d ≤ s) :
    (distinct hd).E (fun I => pool a (land x g I)) ≤
      exp (cost a g/s) * (pool a x + cost a g) := by
  let : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
  have he (I : Fin d ↪ Fin s) (i : Fin d) : X x g I i = x (I i) := by
    rw [X_eq]
    have hz : extra g I i = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [I.injective.ne (mem_filter.mp hj).2.ne]
    rw [hz, add_zero]
  have hm (i : Fin d) : (distinct hd).E (fun I => u a (X x g I i)) =
      pool a x / s := by
    have h := (Draw.without (hs := hs) hd).marginal i (fun j => u a (x j))
    apply (eq_div_iff (by positivity : (s : ℝ) ≠ 0)).mpr
    change (Law.uniform (Fin d ↪ Fin s)).E (fun I => u a (X x g I i)) * s = _
    simp only [he]
    exact h
  simp only [pool_land, jump, Law.add, Law.const, Law.sum, Law.scale, hm, ← sum_mul]
  change pool a x + cost a g + cost a g * (pool a x / s) ≤ _
  have hc := pool_nn ha g.size
  have ht := grow (s := s) (pool_nn ha x) (le_refl 0) hc
    (show pool a x ≤ exp 0 * pool a x by simp)
  rw [add_zero] at ht
  simpa only [cost, div_mul_eq_mul_div, mul_div_assoc] using ht

lemma mean_jump (ha : 0 ≤ a) {p : Law (Targets d s)} (hp : Draw d hs p)
    {G : ℝ} (hG : pool a x + cost a g ≤ G) :
    G + p.E (jump a x g) ≤ exp (cost a g/s) * G := by
  have h : p.E (fun I => pool a (land x g I)) ≤
      exp (cost a g/s) * (pool a x + cost a g) := by
    cases hp with
    | independent => exact iid_pool x g ha hs univ
    | without hd => exact distinct_pool x g ha hs hd
  simp only [pool_land, Law.add, Law.const] at h
  have h1 : 1 ≤ exp (cost a g/s) :=
    one_le_exp (div_nonneg (pool_nn ha g.size) (by positivity))
  linarith only [h, mul_le_mul_of_nonneg_left hG (sub_nonneg.mpr h1)]

end
end Bins.Peak
