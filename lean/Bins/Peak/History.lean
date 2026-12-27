import Bins.Peak.Energy

namespace Bins.Peak
noncomputable section
open Finset

variable {n d s j m k : ℕ}

def top (x : Loads s) := univ.sup x

lemma le_top (x : Loads s) (i : Fin s) : x i ≤ top x := le_sup (mem_univ i)

lemma top_le (x : Loads s) {k : ℕ} (h : ∀ i, x i ≤ k) : top x ≤ k :=
  Finset.sup_le fun i _ => h i

/-- Coordinates are used only at counts visited by the game. Fund includes
all losses from splits so far, including the one leaving that count. -/
structure Book where
  moves : Trace
  finalLoad : ℕ → ℕ
  peak : ℕ → ℕ
  fund : ℕ → ℝ → ℝ

def last (x : Loads s) (m : ℕ) : Book :=
  ⟨fun _ => m, fun _ => top x, fun _ => top x, fun _ a => pool a x⟩

def note (x : Loads (s+1)) (m : ℕ) (g : Groups d k) (w : Book) : Book :=
  ⟨record (s+1) m w.moves,
   fun r => if r = s+1 then top x else w.finalLoad r,
   fun r => if r = s+1 then top x else max (top x) (w.peak r),
   fun r a => if r = s+1 then pool a x else loss a g + w.fund r a⟩

/-- The same choices as Play, recording the observations on the way back up. -/
inductive Run (n d : ℕ) : ∀ {s : ℕ}, ℕ → Loads s → ℕ → Law Book → Prop where
  | finish (x : Loads 1) (m : ℕ) : Run n d 0 x m (Law.pure (last x m))
  | delete {s : ℕ} {hs : 0 < s} (x : Loads (s+1)) (m : ℕ)
      (b : Fin (s+1)) (g : Groups d (x b))
      {p : Law (Targets d s)} (hp : Draw d hs p)
      (next : Targets d s → Law Book)
      (children : ∀ I, Run n d 0 (land (survivors x b) g I) (m + x b) (next I)) :
      Run n d 0 x m ((p.bind next).map (note x m g))
  | place [NeZero n] {j : ℕ} (x : Loads n) (next : Fin n → Law Book)
      (children : ∀ i, Run n d j (put x i) 0 (next i)) :
      Run n d (j+1) x 0 ((Law.uniform (Fin n)).bind next)
  | mix {s j m : ℕ} {x : Loads s} {α : Type} (p : Law α) (next : α → Law Book)
      (children : ∀ i, Run n d j x m (next i)) :
      Run n d j x m (p.bind next)

variable {x : Loads s} {Q : Law Book} {P : Law Trace}

theorem Run.play (h : Run n d j x m Q) : Play n d j x m (Q.map Book.moves) := by
  induction h with
  | finish x m => exact Play.finish x m
  | delete x m b g hp next _ ih =>
    exact Play.delete x m b g hp (fun i => (next i).map Book.moves) ih
  | place x next _ ih => exact Play.place x (fun i => (next i).map Book.moves) ih
  | mix p next _ ih => exact Play.mix p (fun i => (next i).map Book.moves) ih

theorem lift_play (h : Play n d j x m P) :
    ∃ Q, Run n d j x m Q ∧ Q.map Book.moves = P := by
  induction h with
  | finish x m => exact ⟨_, Run.finish x m, rfl⟩
  | delete x m b g hp next _ ih =>
    choose q run eq using ih
    rw [← funext eq]
    exact ⟨_, Run.delete x m b g hp q run, rfl⟩
  | place x next _ ih =>
    choose q run eq using ih
    rw [← funext eq]
    exact ⟨_, Run.place x q run, rfl⟩
  | mix p next _ ih =>
    choose q run eq using ih
    rw [← funext eq]
    exact ⟨_, Run.mix p q run, rfl⟩

def Start (n d : ℕ) (Q : Law Book) :=
  Run n d n (fun _ : Fin n => 0) 0 Q ∨ Run n d 0 (fun _ : Fin n => 1) 0 Q

theorem standard_iff : Standard n d P ↔ ∃ Q, Start n d Q ∧ Q.map Book.moves = P := by
  constructor
  · rintro (h | h)
    · obtain ⟨q,hq,e⟩ := lift_play h
      exact ⟨q, Or.inl hq, e⟩
    obtain ⟨q,hq,e⟩ := lift_play h
    exact ⟨q, Or.inr hq, e⟩
  rintro ⟨q,hq,rfl⟩
  exact hq.imp Run.play Run.play

end
end Bins.Peak
