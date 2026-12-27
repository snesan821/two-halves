import Bins.Landing

namespace Bins
noncomputable section
open Finset

/-- We use only positive normalized linear expectations. The game below
constructs them by finite uniform choices and composition. -/
structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  const (c : ℝ) : E (fun _ => c) = c
  add (f g : α → ℝ) : E (fun i => f i + g i) = E f + E g
  scale (c : ℝ) (f : α → ℝ) : E (fun i => c * f i) = c * E f
  mono {f g : α → ℝ} : (∀ i, f i ≤ g i) → E f ≤ E g

namespace Law

variable {α β : Type} (p : Law α)

def pure (x : α) : Law α where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono h := h x

def bind (f : α → Law β) : Law β where
  E g := p.E fun i => (f i).E g
  const c := by simp_rw [Law.const]
  add g h := by simp_rw [Law.add]
  scale c g := by simp_rw [Law.scale]
  mono h := p.mono fun i => (f i).mono h

def map (f : α → β) : Law β := p.bind fun x => pure (f x)

theorem sum (A : Finset β) (u : α → β → ℝ) :
    p.E (fun i => ∑ j ∈ A, u i j) = ∑ j ∈ A, p.E (fun i => u i j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Law.const]
  | insert a A ha ih => simp only [sum_insert ha, Law.add, ih]

theorem sub (f g : α → ℝ) : p.E (fun i => f i - g i) = p.E f - p.E g := by
  simpa [sub_eq_add_neg] using (p.add f (fun i => (-1) * g i)).trans
    (congrArg (p.E f + ·) (p.scale (-1) g))

theorem bound {f : α → ℝ} {a : ℝ} (hf : ∀ i, f i ≤ a) : p.E f ≤ a :=
  (p.mono (g := fun _ => a) hf).trans_eq (p.const a)

theorem nonneg {f : α → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ p.E f :=
  (p.const 0).ge.trans (p.mono hf)

variable (α) [Fintype α] [Nonempty α]

def uniform : Law α where
  E f := (∑ i, f i) / Fintype.card α
  const c := by
    have hn : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [mul_div_cancel_left₀ _ hn]
  add f g := by rw [sum_add_distrib, add_div]
  scale c f := by rw [← mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem perm (e : Equiv.Perm α) (f : α → ℝ) :
    (uniform α).E (fun x => f (e x)) = (uniform α).E f := by
  change (∑ x, f (e x)) / _ = (∑ x, f x) / _
  rw [Equiv.sum_comp]

end Law

variable {s d : ℕ}

/-- Every tuple is equally likely. -/
def iid (d : ℕ) (hs : 0 < s) : Law (Targets d s) :=
  letI : NeZero s := ⟨hs.ne'⟩
  Law.uniform _

/-- Every ordered injection is equally likely. -/
def distinct (hd : d ≤ s) : Law (Targets d s) :=
  letI : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
  (Law.uniform (Fin d ↪ Fin s)).map fun I => I

/-- Either convention is allowed after any history. -/
inductive Draw (d : ℕ) (hs : 0 < s) : Law (Targets d s) → Prop where
  | independent : Draw d hs (iid d hs)
  | without (hd : d ≤ s) : Draw d hs (distinct hd)

variable {hs : 0 < s} {p : Law (Targets d s)}

lemma Draw.symmetry (hp : Draw d hs p) (e : Equiv.Perm (Fin s)) (f : Targets d s → ℝ) :
    p.E (fun I => f (e ∘ I)) = p.E f := by
  cases hp with
  | independent =>
    let : NeZero s := ⟨hs.ne'⟩
    exact Law.perm _ (Equiv.arrowCongr (Equiv.refl _) e) f
  | without hd =>
    let : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
    exact Law.perm _ (Equiv.embeddingCongr (Equiv.refl _) e)
      (fun I : Fin d ↪ Fin s => f I)

/-- Resampling a coordinate of a product draw, keeping all the others fixed. -/
lemma resample (hs : 0 < s) (i : Fin d) (f : Targets d s → ℝ) :
    (iid d hs).E f * s =
      (iid d hs).E (fun I => ∑ a, f (Function.update I i a)) := by
  let : NeZero s := ⟨hs.ne'⟩
  let P := iid d hs
  let g := fun (a b : Fin s) (I : Targets d s) =>
    if I i = b then f (Function.update I i a) else 0
  have hg (a b : Fin s) :
      P.E (g a b) = P.E (fun I => if I i = a then f I else 0) := by
    let e : Equiv.Perm (Targets d s) :=
      Equiv.piCongrRight fun j => if j = i then Equiv.swap a b else Equiv.refl _
    have he (I : Targets d s) : e I = Function.update I i (Equiv.swap a b (I i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e]
      · simp [e, hj]
    have hperm : P.E (fun I => g a b (e I)) = P.E (g a b) := Law.perm _ e _
    rw [← hperm]
    congr 1
    funext I
    rw [he]
    have hi : Equiv.swap a b (I i) = b ↔ I i = a :=
      (Equiv.swap a b).injective.eq_iff' (Equiv.swap_apply_left a b)
    by_cases h : I i = a
    · simp only [g, Function.update_self, hi, ite_eq_left h, Function.update_idem]
      rw [← h, Function.update_eq_self]
    · simp [g, hi, h]
  calc
    _ = (∑ a, P.E (fun I => if I i = a then f I else 0)) * s := by
      rw [← Law.sum]; simp [P]
    _ = ∑ a, ∑ b, P.E (g a b) := by simp [hg, mul_sum, mul_comm]
    _ = _ := by
      unfold g
      simp_rw [← Law.sum]
      simp [P]

lemma Draw.marginal (hp : Draw d hs p) (i : Fin d) (f : Fin s → ℝ) :
    p.E (fun I => f (I i)) * s = ∑ j, f j := by
  let w := fun j => p.E (fun I => if I i = j then (1:ℝ) else 0)
  have hw (a b) : w a = w b := by
    have he := hp.symmetry (Equiv.swap a b)
      (fun I => if I i = b then (1:ℝ) else 0)
    have hi (u : Fin s) : Equiv.swap a b u = b ↔ u = a :=
      (Equiv.swap a b).injective.eq_iff' (Equiv.swap_apply_left a b)
    simpa only [Function.comp_apply, hi] using he
  have h1 (a) : w a * s = 1 := by
    calc
      _ = ∑ j : Fin s, w j := by simp [← hw a, mul_comm]
      _ = _ := by unfold w; rw [← Law.sum]; simp [Law.const]
  calc
    _ = (∑ j, f j * w j) * s := by
      unfold w
      simp_rw [← Law.scale, ← Law.sum, mul_ite, mul_one, mul_zero]
      simp
    _ = _ := by simp [sum_mul, mul_assoc, h1]

lemma Draw.collision (hp : Draw d hs p) {i j : Fin d} (hij : j ≠ i) :
    p.E (fun I => if I j = I i then 1 else 0) * s ≤ 1 := by
  cases hp with
  | independent =>
    rw [resample hs i]
    simp [Function.update_of_ne hij, Law.const]
  | without hd =>
    let : Nonempty (Fin d ↪ Fin s) := ⟨Fin.castLEEmb hd⟩
    change (Law.uniform (Fin d ↪ Fin s)).E (fun I => if I j = I i then 1 else 0) * s ≤ 1
    simp [EmbeddingLike.apply_eq_iff_eq, hij, Law.const]

end
end Bins
