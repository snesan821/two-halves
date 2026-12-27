import Bins.Peak.Lower

namespace Bins.Peak
noncomputable section
open Real Filter Topology

theorem rounds_grow (d : ℕ) : Tendsto (rounds d) atTop atTop := by
  refine tendsto_atTop.mpr fun i => eventually_atTop.mpr ?_
  obtain ⟨m,hm⟩ := exists_nat_gt (tower (i+offset d+2))
  refine ⟨m,fun r hr => ?_⟩
  have h1 : i + offset d + 2 < star r := by
    by_contra! h
    exact (hm.trans_le (Nat.cast_le.mpr hr)).not_ge ((star_upper r).trans (tower_mono h))
  unfold rounds
  omega

theorem upper_vanishes {d : ℕ} (hd : 2 ≤ d) : Tendsto (failure d) atTop (𝓝 0) := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (6600*d)
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast
    (show 1 < d by omega) : (1:ℝ) < d)).comp (rounds_grow d)
  unfold failure
  simpa only [zero_add, Function.comp_apply] using h1.add (h2.const_div_atTop 1)

theorem lower_vanishes (d : ℕ) : Tendsto (lowerError d) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => 1 + log r) atTop atTop := by
    exact tendsto_atTop_mono (f := fun r : ℕ => log r)
      (fun _ => le_add_of_nonneg_left zero_le_one) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop (3318*d)) (eventually_atTop.mpr ⟨1,fun r hr => lowerError_nn d hr⟩)
    (eventually_atTop.mpr ⟨1,?_⟩)
  intro r hr
  have h1 := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  exact (le_div_iff₀ (by positivity : 0 < 1+log r)).mpr (lowerError_weight d hr)

end
end Bins.Peak
