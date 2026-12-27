import Bins.Peak.Height

namespace Bins.Peak
noncomputable section
open Real Finset
open scoped Classical

variable {n d r s : ℕ} {P : Law Book}

namespace Aim

def exceptional (p : Aim d) (w : Book) :=
  good p.n (2*p.r) w ∧ p.miss w

lemma prefix_play (p : Aim d) (hd : 2 ≤ d) (hn : 2*p.r ≤ p.n)
    (ht : p.height = aimLoad p.n d p.r) (hs : 2*p.r ≤ s) (x : Loads s) (hx : ∑ i, x i = p.n)
    (m : ℕ) : ∃ P, Uses p.n d p.rule 0 x m P ∧ prob P p.exceptional ≤ stageError d p.r := by
  have hr := p.hr
  induction s generalizing m with
  | zero => omega
  | succ s ih =>
    by_cases he : s+1 = 2*p.r
    · suffices aux : ∀ y : Loads (2*p.r), (∑ i, y i) = p.n →
          ∃ P, Uses p.n d p.rule 0 y m P ∧ prob P p.exceptional ≤ stageError d p.r by
        exact (he.symm ▸ aux : ∀ y : Loads (s+1), (∑ i, y i) = p.n →
          ∃ P, Uses p.n d p.rule 0 y m P ∧ prob P p.exceptional ≤ stageError d p.r) x hx
      intro y hy
      by_cases h : pool (seed p.n (2*p.r)) y ≤ ((2*p.r:ℕ):ℝ)/40
      · obtain ⟨q,hq,hb⟩ := p.from_supply hd hn ht y hy h m
        exact ⟨q,hq,(sub_event (fun _ he => he.2)).trans hb⟩
      obtain ⟨q,hq⟩ := p.any (by omega) y m
      refine ⟨q,hq,?_⟩
      apply hq.run.safe (by omega : 0 < 2*p.r) le_rfl (by simpa using hy)
      intro w hw
      split
      · rename_i hit
        exact False.elim (h ((hw.live _ (seed_info (by omega) hn).1.le).trans hit.1))
      exact stageError_nn d hr
    have hs' : 0 < s := by omega
    let g := rounded p.hd (x 0)
    let y := fun I : Targets d s => land (survivors x 0) g I
    have hm (I) : ∑ i, y I i = p.n := by
      unfold y
      rw [land_mass,add_comm,(remove_bin x 0).1,hx]
    choose q hq hb using fun I => ih (by omega) (y I) (hm I) (m+x 0)
    refine ⟨_,Uses.delete hs' x m 0 g q hq,?_⟩
    change (p.rule.pick hs').val.E (fun I => prob (q I)
      (fun w => p.exceptional (note x m g w))) ≤ _
    apply (p.rule.pick hs').val.bound
    intro I
    refine (sub_event ?_).trans (hb I)
    intro w hw
    refine ⟨?_,?_⟩
    · have h := hw.1
      simp only [good,note,ite_eq_right (show 2*p.r ≠ s+1 by omega)] at h
      exact (le_add_of_nonneg_left (loss_nn (seed_info (by omega) hn).1.le g)).trans h
    simpa [miss,note,show p.r ≠ s+1 by omega] using hw.2

lemma start_play (p : Aim d) (hd : 2 ≤ d) (hn : 2*p.r ≤ p.n)
    (ht : p.height = aimLoad p.n d p.r) (j : ℕ) (x : Loads p.n) (hx : (∑ i, x i)+j = p.n) :
    ∃ P, Uses p.n d p.rule j x 0 P ∧ prob P p.exceptional ≤ stageError d p.r := by
  have hr := p.hr
  let : NeZero p.n := ⟨by omega⟩
  induction j generalizing x with
  | zero => exact p.prefix_play hd hn ht hn x (by simpa using hx) 0
  | succ j ih =>
    choose q hq hb using fun i => ih (put x i) (by rw [put_mass]; omega)
    exact ⟨_,Uses.place x q hq,(Law.uniform (Fin p.n)).bound hb⟩

end Aim

theorem force_height (hd : 2 ≤ d) (hr : 0 < r) (hn : 2*r ≤ n) (rule : Rule d)
    (j : ℕ) (x : Loads n) (hx : (∑ i, x i) + j = n)
    (std : ∀ {Q}, Run n d j x 0 Q → Start n d Q) :
    ∃ Q, Uses n d rule j x 0 Q ∧
      prob Q (fun w => (w.finalLoad r:ℝ) < aimLoad n d r) ≤ lowerError d r := by
  let p : Aim d := ⟨n,r,aimLoad n d r,rule,by omega,hr⟩
  obtain ⟨q,hq,hb⟩ := p.start_play hd hn rfl j x hx
  refine ⟨q,hq,?_⟩
  have h1 := (std hq.run).seed_bound hd (by omega) hn
  rw [show 6600*d/((2*r:ℕ):ℝ) = 3300*d/(r:ℝ) by push_cast; ring] at h1
  refine (either_event ?_).trans (add_le_add h1 hb)
  intro w hw
  by_cases hg : good n (2*r) w
  · exact Or.inr ⟨hg,hw⟩
  exact Or.inl (lt_of_not_ge hg)

end
end Bins.Peak
