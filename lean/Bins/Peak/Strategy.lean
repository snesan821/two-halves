import Bins.Peak.Tally

namespace Bins.Peak
noncomputable section
open Finset

variable {d n s j m : ℕ} {x : Loads s} {P : Law Book}

/-- Fix the destination convention, including its fallback for small s. -/
structure Rule (d : ℕ) where
  pick : ∀ {s : ℕ} (hs : 0 < s), {p : Law (Targets d s) // Draw d hs p}

def repeatOK (d : ℕ) : Rule d := ⟨fun _ => ⟨_, Draw.independent⟩⟩
def distinctFirst (d : ℕ) : Rule d := ⟨fun {s} _ =>
  if h : d ≤ s then ⟨_, Draw.without h⟩ else ⟨_, Draw.independent⟩⟩

/-- Witness that only the specified draw rule was used. -/
inductive Uses (n d : ℕ) (rule : Rule d) : ∀ {s : ℕ}, ℕ → Loads s → ℕ → Law Book → Prop where
  | finish (x : Loads 1) (m : ℕ) : Uses n d rule 0 x m (Law.pure (last x m))
  | delete {s : ℕ} (hs : 0 < s) (x : Loads (s+1)) (m : ℕ)
      (i : Fin (s+1)) (g : Groups d (x i)) (next : Targets d s → Law Book)
      (children : ∀ I, Uses n d rule 0 (land (survivors x i) g I) (m+x i) (next I)) :
      Uses n d rule 0 x m (((rule.pick hs).val.bind next).map (note x m g))
  | place [NeZero n] {j : ℕ} (x : Loads n) (next : Fin n → Law Book)
      (children : ∀ i, Uses n d rule j (put x i) 0 (next i)) :
      Uses n d rule (j+1) x 0 ((Law.uniform (Fin n)).bind next)

theorem Uses.run {rule : Rule d} (h : Uses n d rule j x m P) : Run n d j x m P := by
  induction h with
  | finish x m => exact Run.finish x m
  | delete hs x m i g next _ ih => exact Run.delete x m i g (rule.pick hs).property next ih
  | place x next _ ih => exact Run.place x next ih

structure Aim (d : ℕ) where
  n : ℕ
  r : ℕ
  height : ℝ
  rule : Rule d
  hd : 0 < d
  hr : 0 < r

namespace Aim
variable (p : Aim d) {E F : ℝ}

def miss (w : Book) := (w.finalLoad p.r : ℝ) < p.height

def Can (x : Loads s) (E : ℝ) :=
  ∀ m, ∃ P, Uses p.n d p.rule 0 x m P ∧ prob P p.miss ≤ E

lemma any (hs : 0 < s) (x : Loads s) (m : ℕ) : ∃ P, Uses p.n d p.rule 0 x m P := by
  induction s generalizing m with
  | zero => omega
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      exact ⟨_, Uses.finish _ _⟩
    let g := rounded p.hd (x 0)
    choose q hq using fun I => ih (by omega) (land (survivors x 0) g I) (m+x 0)
    exact ⟨_, Uses.delete (by omega) x m 0 g q hq⟩

lemma trivial_can (hs : 0 < s) (x : Loads s) (he : 1 ≤ E) : p.Can x E := by
  intro m
  obtain ⟨P,h⟩ := p.any hs x m
  exact ⟨P,h, (P.bound fun _ => by split <;> norm_num : prob P p.miss ≤ 1).trans he⟩

lemma Can.weaken {p : Aim d} (h : p.Can x E) (he : E ≤ F) : p.Can x F := by
  intro m
  obtain ⟨P,hP,hb⟩ := h m
  exact ⟨P,hP,hb.trans he⟩

lemma step {x : Loads (s+1)} (hs : p.r ≤ s) (i : Fin (s+1)) (g : Groups d (x i))
    {cost : Targets d s → ℝ}
    (h : ∀ I, p.Can (land (survivors x i) g I) (cost I))
    (he : (p.rule.pick (p.hr.trans_le hs)).val.E cost ≤ E) : p.Can x E := by
  intro m
  choose q hq hb using fun I => h I (m+x i)
  refine ⟨_, Uses.delete (p.hr.trans_le hs) x m i g q hq, ?_⟩
  change (p.rule.pick (p.hr.trans_le hs)).val.E (fun I =>
    prob (q I) (fun w => p.miss (note x m g w))) ≤ E
  simp only [miss,note,ite_eq_right (show p.r ≠ s+1 by omega)]
  exact ((p.rule.pick (p.hr.trans_le hs)).val.mono hb).trans he

lemma keep (hs : p.r ≤ s) (hx : p.height ≤ top x) : p.Can x 0 := by
  induction s with
  | zero => have := p.hr; omega
  | succ s ih =>
    by_cases he : p.r = s+1
    · intro m
      by_cases hz : s = 0
      · subst s
        have hh : ¬p.miss (last x m) := hx.not_gt
        exact ⟨_, Uses.finish _ _, by simp [prob,Law.pure,hh]⟩
      let g := rounded p.hd (x 0)
      choose q hq using fun I => p.any (by omega) (land (survivors x 0) g I) (m+x 0)
      refine ⟨_, Uses.delete (by omega) x m 0 g q hq, ?_⟩
      change (p.rule.pick (show 0 < s by omega)).val.E (fun I =>
        prob (q I) (fun w => p.miss (note x m g w))) ≤ 0
      simp [prob,miss,note,he,hx.not_gt,Law.const]
    have hsr : p.r ≤ s := by omega
    have := p.hr
    let := Fin.nontrivial_iff_two_le.mpr (show 2 ≤ s+1 by omega)
    obtain ⟨j,_,hj⟩ := exists_max_image univ x univ_nonempty
    obtain ⟨i,hi⟩ := exists_ne j
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hi.symm
    let g := rounded p.hd (x i)
    refine p.step hsr i g (cost := fun _ => 0) (fun I => ih hsr ?_) (Law.const _ _).le
    refine hx.trans (Nat.cast_le.mpr ((top_le x (fun a => hj a (mem_univ _))).trans ?_))
    have e : x j = survivors x i k := by simp [survivors,hk]
    exact e.le.trans ((land_ge _ _ I k).trans (le_top _ _))

end Aim
end
end Bins.Peak
