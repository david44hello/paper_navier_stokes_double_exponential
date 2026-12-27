-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Curl
public import CriticalFlow.SlabTheorem

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # Space translation and backwards time -/

def reverseField (w : Velocity) (s : ℝ) (y : Space) : Velocity :=
  fun t x => w (s-t) (y+x)

theorem shift_dx (v : Space → Space) (y : Space) (i : Fin 3) :
    dx (fun x => v (y+x)) i = fun x => dx v i (y+x) := by
  funext x
  unfold dx
  rw [fderiv_comp_add_left]

theorem shift_grad (w : Velocity) (s t : ℝ) (y x : Space) :
    gradSq (reverseField w s y t) x = gradSq (w (s-t)) (y+x) := by
  unfold reverseField
  simp only [gradSq,shift_dx]

theorem reverse_operator (w : Velocity) (s : ℝ) (y : Space) (t : ℝ) (x : Space) :
    backward (reverseField w s y) t x = -forwardHeat w (s-t) (y+x) := by
  have he := deriv_comp_const_sub (fun r => w r (y+x)) s t
  unfold reverseField backward forwardHeat
  simp only [lap,shift_dx]
  rw [he]
  abel

theorem energy_shift (v : Space → Space) (y : Space) (r : ℝ) :
    energy (fun x => v (y+x)) (ball 0 r) = energy v (ball y r) := by
  have h : (ball (0 : Space) r).indicator (fun x => ‖v (y+x)‖^2) =
      (fun x => (ball y r).indicator (fun z => ‖v z‖^2) (y+x)) := by
    funext x
    simp [Set.indicator,mem_ball,dist_eq_norm]
  unfold energy
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball, h]
  exact integral_add_left_eq_self _ _

/-- Spatial and temporal changes of coordinates preserve smoothness on
any closed region whose image is in the original domain. -/
theorem smooth_reverse {w : Velocity} {I J : Set ℝ} {U B : Set Space}
    (hw : smooth w U I) {s : ℝ} {y : Space}
    (ht : ∀ t ∈ J, s-t ∈ I) (hx : ∀ x ∈ B, y+x ∈ U) :
    smooth (reverseField w s y) B J := by
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Space => (s-z.1,y+z.2)) := by fun_prop
  exact (show ContDiffOn ℝ ∞ (Function.uncurry w) (I ×ˢ U) from hw).comp hc.contDiffOn
    (fun z hz => ⟨ht _ hz.1,hx _ hz.2⟩)

theorem extension_on_ball (ext : SmoothExtension) {L T R : ℝ} (ht : L < T) (hr : 0 < R)
    {z : Velocity} (hz : smooth z (closedBall 0 R) (Icc L T)) :
    ∃ w : Velocity, ContDiff ℝ ∞ (Function.uncurry w) ∧
      ∀ t ∈ Icc L T, EqOn (w t) (z t) (closedBall 0 R) := by
  have hn : (interior (Icc L T ×ˢ closedBall (0:Space) R)).Nonempty := by
    have h : ((L+T)/2,(0:Space)) ∈ Ioo L T ×ˢ ball (0:Space) R :=
      ⟨⟨by linarith,by linarith⟩,mem_ball_self hr⟩
    exact ⟨_,mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds h) (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))⟩
  obtain ⟨F,hF,_,he⟩ := ext _ (isCompact_Icc.prod (isCompact_closedBall _ _))
    ((convex_Icc _ _).prod (convex_closedBall _ _)) hn _ hz
  exact ⟨Function.curry F,hF,fun _ h _ hx => he ⟨h,hx⟩⟩

end CriticalFlow
