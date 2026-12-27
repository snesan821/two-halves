import Bins.Statement

namespace Bins
open Real

-- Odd halves, two equal targets, and no other live bin.
example : land (fun _ : Fin 1 => 0) (halves 5) (fun _ => 0) 0 = 5 := by
  simp [land, landOn, halves, Fin.sum_univ_two]

example : X (fun _ : Fin 1 => 0) (halves 5) (fun _ => 0) 1 = 2 := by
  simp [X, landOn, halves, Finset.sum_filter]

-- One empty group and distinct destinations.
example : land (fun _ : Fin 2 => 1) (halves 1) id 1 = 2 := by
  simp [land, landOn, halves]

-- Distinct first, then both groups must land on the remaining bin.
example : ∃ P, From 2 (fun _ : Fin 3 => 1) P := by
  let x : Loads 3 := fun _ => 1
  let y (I : Targets 2 2) := land (survivors x 0) (halves (x 0)) I
  have child (I : Targets 2 2) : ∃ Q, Play 3 2 0 (y I) (0 + x 0) Q := by
    refine ⟨_, Play.delete (y I) _ 0 (halves _) (Draw.independent (hs := Nat.one_pos))
      (fun _ => Law.pure (fun _ => 0 + x 0 + y I 0)) ?_⟩
    exact fun _ => Play.finish _ _
  choose next play using child
  exact ⟨_, Play.delete x 0 0 (halves _) (Draw.without (hs := by decide) le_rfl) next play⟩

-- The two-group case needs no side condition on even loads.
example {n : ℕ} (hn : 2 ≤ n) {P : Law Trace} (hp : Standard n 2 P) :
    prob P (fun R => ∃ r : ℕ, 1 ≤ r ∧ 2*r ≤ n ∧
      27 * scale n 2 * log ((n : ℝ)/r) < h * R r) ≤ 152 / n :=
  deep_horizons hn (by decide) hp

end Bins
