import Bins.Peak.Soundness
import Bins.Peak.Drift
import Bins.Peak.Clipping

namespace Bins.Peak
noncomputable section
open Finset Real

variable {d n s j r k : ℕ} {l a v M T B A : ℝ} {day : ℕ → ℝ}

def cash (D : ℝ → ℝ) (x : Loads s) (j : ℕ) (a : ℝ) :=
  D a + pool a x + j * u a 1

def debit (D : ℝ → ℝ) (g : Groups d k) := fun a => D a + loss a g

lemma cash_nn {D : ℝ → ℝ} (hD : ∀ t, 0 ≤ t → 0 ≤ D t) (x : Loads s) (j : ℕ)
    (ha : 0 ≤ a) : 0 ≤ cash D x j a :=
  add_nonneg (add_nonneg (hD _ ha) (pool_nn ha x)) (mul_nonneg (by positivity) (u_nn ha zero_le_one))

lemma cash_land (D : ℝ → ℝ) (x : Loads (s+1)) (b : Fin (s+1)) (g : Groups d (x b))
    (I : Targets d s) (a : ℝ) :
    cash (debit D g) (land (survivors x b) g I) 0 a =
    cash D x 0 a + jump a (survivors x b) g I := by
  unfold debit cash loss
  rw [pool_land, pool_remove a x b]
  ring

lemma cash_put (D : ℝ → ℝ) (x : Loads s) (i : Fin s) (j : ℕ) (a : ℝ) :
    cash D (put x i) j a = cash D x (j+1) a + u a 1 * u a (x i) := by
  unfold cash
  rw [pool_put, Nat.cast_succ]
  ring

structure Account (d n r : ℕ) (l a v M T B A : ℝ) (day : ℕ → ℝ) (f : Funding a v T B) : Prop where
  hd : 1 ≤ d
  hr : 0 < r
  hl : 0 ≤ l
  ha : 0 ≤ a
  hav : a ≤ v
  ht : 0 ≤ T
  hA : 0 ≤ A
  base : l = a → exp B * (n * u a 1 + T) ≤ M + l*n
  pos : ∀ s : ℕ, r ≤ s → 0 ≤ day s
  pay : ∀ {s k : ℕ}, r ≤ s → ∀ g : Groups d k, ∃ q,
    cost a g / s ≤ q ∧ cost v g / s ≤ f.rate*q ∧ q + day s ≤ A * loss l g + day (s+1)

def reserve (n s j : ℕ) (l I M A : ℝ) (day : ℕ → ℝ) (D : ℝ → ℝ) :=
  A * (M - D l) + day s + j * (I / n)

def value {d : ℕ} (n j : ℕ) {a v T B : ℝ} (f : Funding a v T B) (Q : ℝ)
    (D : ℝ → ℝ) (x : Loads s) :=
  shield (n * u a 1) T (d*f.credit Q) Q (cash D x j a) (cash D x j v)

variable {f : Funding a v T B} (ac : Account d n r l a v M T B A day f)
  {D : ℝ → ℝ} (hD : ∀ t, 0 ≤ t → 0 ≤ D t) {Q : ℝ} (hQ : 0 ≤ Q) (hb : Q ≤ B)

lemma Funding.pay {a v T B Q q : ℝ} (f : Funding a v T B) (d : ℕ) (hQ : 0 ≤ Q) (hq : 0 ≤ q) :
    ∃ K, 0 ≤ K ∧ ScaledClip a v T K (exp (-(Q+q))) ∧
    (d*f.credit (Q+q)+d*K)*exp (f.rate*q) ≤ d*f.credit Q+d*K := by
  obtain ⟨K,hk,hc,he⟩ := f.step Q q hQ hq
  exact ⟨K,hk,hc,by linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]⟩

include ac hD hQ hb in
lemma value_delete (x : Loads (s+1)) (b : Fin (s+1)) (g : Groups d (x b))
    {hs : 0 < s} {p : Law (Targets d s)} (hp : Draw d hs p)
    {q : ℝ} (h1 : cost a g/s ≤ q) (h2 : cost v g/s ≤ f.rate*q) :
    p.E (fun I => value (d := d) n 0 f (Q+q) (debit D g)
      (land (survivors x b) g I)) ≤ value (d := d) n 0 f Q D x := by
  have hv := ac.ha.trans ac.hav
  have mean (t z : ℝ) (ht : 0 ≤ t) (htv : cost t g/s ≤ z) :
      cash D x 0 t + p.E (jump t (survivors x b) g) ≤ exp z * cash D x 0 t := by
    refine (mean_jump (survivors x b) g ht hp ?_).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr htv) (cash_nn hD _ _ ht))
    simp only [cash, pool_remove t x b, Nat.cast_zero, zero_mul, add_zero]
    linarith only [hD t ht, sub_nonneg.mp (loss_nn ht g)]
  obtain ⟨K,hk,hc,he⟩ := f.pay d hQ
    ((div_nonneg (pool_nn ac.ha g.size) (by positivity)).trans h1)
  simp only [value, cash_land]
  exact shield_step (mul_nonneg (Nat.cast_nonneg _) hk)
    (mul_nonneg (Nat.cast_nonneg _) (f.nonneg _ hb)) (cash_nn hD _ _ hv) he
    (jump_nn ac.ha _ _) (jump_nn hv _ _) (clip_jump ac.hd hc _ _)
    (mean a _ ac.ha h1) (mean v _ hv h2)

include ac hD hQ hb in
lemma value_place [NeZero n] (x : Loads n) (j : ℕ) :
    (Law.uniform (Fin n)).E (fun i => value (d := d) n j f (Q + f.initial/n) D
      (put x i)) ≤ value (d := d) n (j+1) f Q D x := by
  have hv := ac.ha.trans ac.hav
  have mean (t z : ℝ) (ht : 0 ≤ t) (htv : u t 1/n ≤ z) :
      cash D x (j+1) t + (Law.uniform (Fin n)).E (fun i => u t 1 * u t (x i)) ≤
      exp z * cash D x (j+1) t := by
    refine (put_mean ht x ?_).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr htv) (cash_nn hD _ _ ht))
    exact (le_add_of_nonneg_left (hD _ ht)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (u_nn ht zero_le_one)))
  obtain ⟨K,hk,hc,he⟩ := f.pay d hQ (div_nonneg ((u_nn ac.ha zero_le_one).trans f.first)
    (Nat.cast_nonneg n))
  simp only [value, cash_put]
  refine shield_step (mul_nonneg (Nat.cast_nonneg _) hk)
    (mul_nonneg (Nat.cast_nonneg _) (f.nonneg _ hb)) (cash_nn hD _ _ hv) he
    (fun i => mul_nonneg (u_nn ac.ha zero_le_one) (u_nn ac.ha (Nat.cast_nonneg _)))
    (fun i => mul_nonneg (u_nn hv zero_le_one) (u_nn hv (Nat.cast_nonneg _)))
    ?_ (mean a _ ac.ha (div_le_div_of_nonneg_right f.first (by positivity)))
    (mean v _ hv (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right f.second (by positivity)))
  intro i
  exact (hc _ _ zero_le_one (Nat.cast_nonneg (x i))).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk (by exact_mod_cast ac.hd))
      (mul_nonneg (u_nn hv zero_le_one) (u_nn hv (Nat.cast_nonneg _))))

end
end Bins.Peak
