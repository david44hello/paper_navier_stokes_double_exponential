-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BoxDomain

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

theorem extend_bounds {v w : Velocity} {S P a b : ℝ} (hs : 0 < S)
    (hv : inSlab v S P a b) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hk : HasCompactSupport (Function.uncurry w))
    (he : ∀ t ∈ Icc 0 S, EqOn (w t) (v t) (closure (box a))) :
    Extended w S P a b := by
  have hboth (x : Space) (hx : x ∈ box a) : Icc 0 S ⊆
      {t | ‖backward w t x‖ ≤ b * Real.sqrt (gradSq (w t) x) + P * ‖w t x‖ ∧
        ‖w t x‖ + Real.sqrt (gradSq (w t) x) ≤ P} := by
    have h₁ := (smooth_time hw x).continuous.norm
    have h₂ := (smooth_time (smooth_backward hw) x).continuous.norm
    have h₃ : Continuous (fun t => Real.sqrt (gradSq (w t) x)) :=
      (continuous_finsetSum _ (fun i _ => (smooth_time (smooth_partial hw i) x).continuous.norm.pow 2)).sqrt
    rw [← closure_Ioo hs.ne]
    apply closure_minimal
    · intro t ht
      have ht' := Ioo_subset_Icc_self ht
      have e₁ : w t =ᶠ[𝓝 x] v t := (open_box a).eventually_mem hx |>.mono
        (fun y hy => he t ht' (subset_closure hy))
      have e₂ : (fun s => w s x) =ᶠ[𝓝 t] (fun s => v s x) :=
        (isOpen_Ioo.eventually_mem ht).mono fun s h => he s (Ioo_subset_Icc_self h) (subset_closure hx)
      have h₄ : backward w t x = backward v t x := by
        unfold backward
        rw [e₂.deriv_eq,lap_congr e₁]
      simp only [mem_ofPred_eq,h₄,gradSq_congr e₁,e₁.eq_of_nhds]
      exact hv.2 _ ht _ hx
    · rw [ofPred_and]
      exact (isClosed_le h₂ ((h₃.const_mul b).add (h₁.const_mul P))).inter
        (isClosed_le (h₁.add h₃) continuous_const)
  exact ⟨hw,hk,(fun _ ht x hx => (hboth x hx ht).1),(fun _ ht x hx => (hboth x hx ht).2)⟩

theorem observed_ball_inside {a d m S : ℝ} (ha : 100 ≤ a) (hs : S ≤ 1)
    (hm : 0 < m) (hms : m ≤ S) (hd : 4 ≤ d) (hmd : 20 ≤ m*d)
    (hda : d ≤ m*a/4) : ball (d • direction 0) 1 ⊆ box a := by
  intro x hx
  have ht : (0:ℝ) ∈ Icc 0 (S-m) := ⟨le_rfl,by linarith⟩
  have hp := (near_weight ha hs ht hm hd hmd hda hx).1
  exact buffer (by linarith : 1 ≤ a) hp (mem_ball_self (by norm_num))

end Slab

/-- Lemma 3.1 from Tao's general weighted estimate and standard smooth
cutoff and extension facts. The field need only satisfy the hypotheses
inside the box. -/
theorem slab_estimate (tao : Tao41) (cut : SmoothCutoffs) (ext : SmoothExtension) :
    SlabEstimate := by
  obtain ⟨C,hC,H⟩ := Slab.slab_extended tao cut
  refine ⟨C,q,hC,by unfold q; norm_num,?_⟩
  intro S P a m d hs hs' hp ha hm hms hd hmd hda v hv
  have hS : 0 < S := by linarith
  have ha' : 100 ≤ a := by nlinarith
  obtain ⟨w,hw,hk,he⟩ := Slab.box_extension hS (by linarith : 1 ≤ a) ext hv.1
  have h := H S P a m d hs hs' hp ha hm hms hd hmd hda w
    (Slab.extend_bounds hS hv hw hk he)
  have eq (t : ℝ) (ht : t ∈ Icc 0 S) (B : Set Space) (hB : B ⊆ box a) (hmB : MeasurableSet B) :
      energy (w t) B = energy (v t) B := by
    apply setIntegral_congr_fun hmB
    intro x hx
    simp [he t ht (subset_closure (hB hx))]
  have e₁ : (∫ t in Icc 0 (S-m), energy (w t) (ball (d • direction 0) 1)) =
      ∫ t in Icc 0 (S-m), energy (v t) (ball (d • direction 0) 1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact eq t ⟨ht.1,by linarith [ht.2]⟩ _
      (Slab.observed_ball_inside ha' hs' hm hms hd hmd hda) measurableSet_ball
  rwa [e₁,eq 0 ⟨le_rfl,hS.le⟩ _ Subset.rfl (Slab.box_measurable a)] at h

end CriticalFlow
