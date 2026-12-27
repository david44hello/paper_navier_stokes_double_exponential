-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.SlabCost

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Slab

/-- The weighted estimate for smooth compactly extended fields.
The size and equation assumptions are required only in the specified box. -/
theorem slab_extended (tao : Tao41) (cut : SmoothCutoffs) :
    ∃ C : ℝ, 0 < C ∧ ∀ S P a m d : ℝ, 1/2 ≤ S → S ≤ 1 → 1 ≤ P →
      100*(1+P^2) ≤ a → 0 < m → m ≤ S → 4 ≤ d → 20 ≤ m*d → d ≤ m*a/4 →
      ∀ v : Velocity, Extended v S P a q →
      (∫ t in Icc 0 (S-m), energy (v t) (ball (d • direction 0) 1)) ≤
        C*a^10 * exp (-a*m*d/4) + C*exp (C*a^2) * energy (v 0) (box a) := by
  obtain ⟨C,hC,hcut⟩ := cut
  refine ⟨constant C,by linarith [constant_lower C],?_⟩
  intro S P a m d hS hS' hp ha hm _ hd hmd hda v hv
  have ha' : 100 ≤ a := by nlinarith
  have ha₀ : 1 ≤ a := by linarith
  have hs : 0 < S := by linarith
  have hb : 3*q^2 ≤ 2*q := by unfold q; norm_num
  obtain ⟨χ,hχ⟩ := hcut (box a) (open_box _) (isBounded_ball.subset (box_in_ball ha₀))
  have h₁ := observation hS' ha' hm hd hmd hda hχ hv
  have h₂ := weighted_bound tao hs hS' ha hb (trunc_smooth hχ hv) (trunc_compact χ hv)
    (fun t => Subset.trans subset_closure (trunc_supp hχ v t))
    (loss_finite ha₀ C P S) (fun t _ => loss_nonneg C P a t)
    (fun _ ht _ hx => cutoff_ineq hχ hv ha' hC hp (by unfold q; norm_num) hS' ht hx)
  have hy : 0 ≤ energy (v 0) (box a) := integral_nonneg (fun _ => sq_nonneg _)
  apply absorb_volume_loss C hp ha hmd hy
  linarith only [h₁,h₂,final_flux hχ hv ha' hC hs.le,initial_flux hχ hv ha' hs.le hS',
    loss_total (a := a) hs.le hS' C P]

end Slab
end CriticalFlow
