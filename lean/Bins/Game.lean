import Bins.Barrier

namespace Bins
noncomputable section
open Finset Real

/-- R r counts all displaced balls up to and including the deletion leaving r bins.
Only coordinates 1 through the starting number of bins are used. -/
abbrev Trace := ℕ → ℕ

def record (s m : ℕ) (R : Trace) : Trace := fun r => if r = s then m else R r

/-- Play n d j x m P describes the law P of the remaining trace. There are
j initial balls still to place, x gives the live loads, m moves have been made.
The bin and split are chosen at the node. Only the continuation sees I.
The constructor mix permits private randomization at any history. -/
inductive Play (n d : ℕ) : ∀ {s : ℕ}, ℕ → Loads s → ℕ → Law Trace → Prop where
  | finish (x : Loads 1) (m : ℕ) : Play n d 0 x m (Law.pure (fun _ => m))
  | delete {s : ℕ} {hs : 0 < s} (x : Loads (s+1)) (m : ℕ)
      (b : Fin (s+1)) (g : Groups d (x b))
      {p : Law (Targets d s)} (hp : Draw d hs p)
      (next : Targets d s → Law Trace)
      (children : ∀ I, Play n d 0 (land (survivors x b) g I) (m + x b) (next I)) :
      Play n d 0 x m ((p.bind next).map (record (s+1) m))
  | place [NeZero n] {j : ℕ} (x : Loads n) (next : Fin n → Law Trace)
      (children : ∀ i, Play n d j (put x i) 0 (next i)) :
      Play n d (j+1) x 0 ((Law.uniform (Fin n)).bind next)
  | mix {s j m : ℕ} {x : Loads s} {α : Type} (p : Law α) (next : α → Law Trace)
      (children : ∀ i, Play n d j x m (next i)) :
      Play n d j x m (p.bind next)

def From {n : ℕ} (d : ℕ) (x : Loads n) (P : Law Trace) := Play n d 0 x 0 P

/-- Starting at the empty table with n independent uniform balls, or flat. -/
def Standard (n d : ℕ) (P : Law Trace) :=
  Play n d n (fun _ : Fin n => 0) 0 P ∨ From d (fun _ : Fin n => 1) P

/-- Every such bet can be cashed out at one adaptively chosen horizon. -/
def Fair (H : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {α : Type} {p : Law α} {t a v : ℝ} {a' v' : α → ℝ},
    Step p t a v a' v' → 0 ≤ v →
    p.E (fun i => H t (a' i) (v' i)) ≤ H (t+1) a v

/-- For arbitrary starts we can also use a sharper bound that only has
to hold on deletion steps. -/
def DuringPlay (n d : ℕ) (H : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {s : ℕ} {hs : 0 < s} {p : Law (Targets d s)} (x : Loads (s+1)),
    s+1 ≤ n → (∑ i, x i) = n → ∀ (b : Fin (s+1)) (g : Groups d (x b)), Draw d hs p → ∀ m : ℕ,
    p.E (fun I => H s (D n d (land (survivors x b) g I) (m + x b))
      (V n (land (survivors x b) g I))) ≤ H (s+1) (D n d x m) (V n x)

variable {n d s j m : ℕ} {x : Loads s} {P : Law Trace}

/-- The payoff either stops at the current count or passes to the next count.
No optional-stopping theorem or filtration hypotheses are required. -/
theorem Play.bound (hp : Play n d j x m P) (hd : 2 ≤ d)
    (hn : 0 < n) (hs : s ≤ n) (hx : (∑ i, x i) + j = n)
    {H : ℝ → ℝ → ℝ → ℝ} (hh : Fair H ∨ j = 0 ∧ DuringPlay n d H) (pay : ℕ → Trace → ℝ)
    (halt : ∀ (x : Loads 1) (m : ℕ), pay 1 (fun _ => m) ≤ H 1 (D n d x m) (V n x))
    (step : ∀ {s : ℕ}, 0 < s → s+1 ≤ n → ∀ (x : Loads (s+1)) (m : ℕ),
      (∀ R, pay (s+1) (record (s+1) m R) ≤ H (s+1) (D n d x m) (V n x)) ∨
      (∀ R, pay (s+1) (record (s+1) m R) ≤ pay s R)) :
    P.E (pay s) ≤ H ((s : ℝ) + j) (D n d x m) (V n x) := by
  induction hp with
  | finish x m => simpa [Law.pure] using halt x m
  | @delete s hpos x m b g p hp next _ ih =>
    simp only [Nat.add_zero] at hx
    simp only [Nat.cast_succ, Nat.cast_zero, add_zero]
    change p.E (fun I => (next I).E (fun R => pay (s+1) (record (s+1) m R))) ≤ _
    rcases step hpos hs x m with ha | ha
    · exact p.bound (fun i => (next i).bound ha)
    have he : p.E (fun I => H s (D n d (land (survivors x b) g I) (m + x b))
        (V n (land (survivors x b) g I))) ≤ H (s+1) (D n d x m) (V n x) := by
      rcases hh with h | ⟨_, h⟩
      · exact h (deletion_step hd (by omega) x hx b g hp m) (V_nonneg _)
      · exact h x hs hx b g hp m
    refine le_trans (p.mono ?_) he
    intro I
    have hl : (∑ i, land (survivors x b) g I i) + 0 = n := by
      rw [add_zero, land_mass, add_comm, (remove_bin x b).1, hx]
    exact ((next I).mono ha).trans (by simpa using ih I (by omega) hl hh)
  | @place inst j x next _ ih =>
    have hf : Fair H := hh.resolve_right (by simp)
    have hmass : ∑ i, x i ≤ n := by omega
    have ht : (0 : ℝ) < n + (j : ℝ) := by positivity
    have hu : (n : ℝ) + j ≤ 2 * n := by
      exact_mod_cast (show n + j ≤ 2 * n by omega)
    rw [Nat.cast_succ, ← add_assoc]
    refine le_trans ((Law.uniform (Fin n)).mono ?_) (hf (put_step hd x hmass ht hu) (V_nonneg _))
    intro i
    exact ih i le_rfl (by rw [put_mass]; omega) (Or.inl hf)
  | mix p next _ ih => exact p.bound fun i => ih i hs hx hh

/-- Event on a single trace, including both endpoints. -/
def Ever (bad : ℕ → ℕ → Prop) (s : ℕ) (R : Trace) :=
  ∃ r, 1 ≤ r ∧ r ≤ s ∧ bad r (R r)

open scoped Classical in
def prob {α : Type} (p : Law α) (A : α → Prop) : ℝ :=
  p.E fun i => if A i then 1 else 0

lemma prob_mono {A B : Trace → Prop} (h : ∀ R, A R → B R) : prob P A ≤ prob P B := by
  apply P.mono
  intro R
  split <;> split <;> norm_num
  exact absurd (h R (by assumption)) (by assumption)

theorem Play.crossing (hp : Play n d j x m P) (hd : 2 ≤ d)
    (hn : 0 < n) (hs : s ≤ n) (hx : (∑ i, x i) + j = n)
    {H : ℝ → ℝ → ℝ → ℝ} (hh : Fair H ∨ j = 0 ∧ DuringPlay n d H)
    (h0 : ∀ (t a v : ℝ), 0 < t → 0 ≤ v → 0 ≤ H t a v)
    (bad : ℕ → ℕ → Prop) {K : ℝ}
    (hit : ∀ {r : ℕ}, 0 < r → r ≤ n → ∀ (x : Loads r) (m : ℕ),
      bad r m → K ≤ H r (D n d x m) (V n x)) :
    K * prob P (Ever bad s) ≤ H ((s : ℝ) + j) (D n d x m) (V n x) := by
  classical
  unfold prob
  rw [← Law.scale]
  apply hp.bound hd hn hs hx hh (fun t R => K * (if Ever bad t R then 1 else 0))
  · intro x m
    split
    · rename_i he
      obtain ⟨r, hr, hr', hb⟩ := he
      have : r = 1 := by omega
      subst r
      simpa using hit Nat.one_pos hn x m hb
    · simpa using h0 1 (D n d x m) (V n x) one_pos (V_nonneg _)
  intro s hpos hsn x m
  by_cases hb : bad (s+1) m
  · left
    intro R
    have he : Ever bad (s+1) (record (s+1) m R) :=
      ⟨s+1, by omega, le_rfl, by simpa [record] using hb⟩
    simpa [he] using hit (Nat.succ_pos _) hsn x m hb
  right
  intro R
  have he : Ever bad (s+1) (record (s+1) m R) ↔ Ever bad s R := by
    constructor
    · rintro ⟨r, hr, hr', hc⟩
      have hn : r ≠ s+1 := by
        rintro rfl
        exact hb (by simpa [record] using hc)
      exact ⟨r, hr, by omega, by simpa [record, hn] using hc⟩
    · rintro ⟨r, hr, hr', hc⟩
      exact ⟨r, hr, by omega, by simpa [record, show r ≠ s+1 by omega] using hc⟩
  simp only [he, le_refl]

end
end Bins
