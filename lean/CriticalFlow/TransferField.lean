-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.TransferCost
public import CriticalFlow.Reverse

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Gaussian

/-- A vorticity interval with quantitative source and differential bounds. -/
structure IntervalData (w : Velocity) (k : Space) (P s₁ s₂ : ℝ) : Prop where
  sm : smooth w univ (Icc s₁ s₂)
  lhs : ∀ s ∈ Icc s₁ s₂, P⁻¹ ≤ energy (w s) (ball k P)
  size : ∀ s ∈ Ioo s₁ s₂, ∀ x,
    ‖w s x‖ + Real.sqrt (gradSq (w s) x) ≤ 10*P
  op : ∀ s ∈ Ioo s₁ s₂, ∀ x,
    ‖forwardHeat w s x‖ ≤ P*(‖w s x‖ + Real.sqrt (gradSq (w s) x))

variable {w : Velocity} {k : Space} {P s₁ s₂ T s : ℝ}

theorem translated_energy {y : Space} {r : ℝ} {z : Space → Space}
    (hz : EqOn z (fun x => w s (y+x)) (ball 0 r)) :
    energy z (ball 0 r) = energy (w s) (ball y r) := by
  rw [← energy_shift (w s) y r]
  apply setIntegral_congr_fun measurableSet_ball
  intro x h
  simp [hz h]

theorem construct_test (ext : SmoothExtension) (hi : IntervalData w k P s₁ s₂)
    (hp : 4 ≤ P) (ht : 0 < T) (hs : s ∈ Icc (s₁ + 2*T) (s₂ - T))
    (y : Space) :
    let D := 2 + P + dist y k
    ∃ v : Velocity, Test v P D T ∧ energy (v 0) (ball 0 1) = energy (w s) (ball y 1) := by
  let D := 2 + P + dist y k
  have hd : P ≤ D := by unfold D; linarith [dist_nonneg (x := y) (y := k)]
  have hd' : 0 < D := by linarith
  have hI : ∀ t ∈ Icc (-T) (2*T), s-t ∈ Icc s₁ s₂ := by
    intro t h
    constructor <;> linarith [hs.1,hs.2,h.1,h.2]
  have hJ : ∀ t ∈ Icc (0:ℝ) T, s-t ∈ Ioo s₁ s₂ := by
    intro t h
    constructor <;> linarith [hs.1,hs.2,h.1,h.2]
  have hr := smooth_reverse (y := y) (B := closedBall 0 (100*D+1)) hi.sm hI
    (fun _ _ => mem_univ _)
  obtain ⟨v,hv,he⟩ := extension_on_ball ext (by linarith : -T < 2*T)
    (by positivity : 0 < 100*D+1) hr
  have hsub : Icc (0:ℝ) T ⊆ Icc (-T) (2*T) := by
    intro t h
    constructor <;> linarith [h.1,h.2]
  have hspace (t : ℝ) (ht' : t ∈ Icc 0 T) (x : Space) (hx : x ∈ closedBall 0 (100*D)) :
      v t =ᶠ[𝓝 x] reverseField w s y t := by
    have h : x ∈ ball (0:Space) (100*D+1) :=
      lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
    filter_upwards [isOpen_ball.mem_nhds h] with z hz
    exact he t (hsub ht') (ball_subset_closedBall hz)
  refine ⟨v,⟨hv,?_,?_⟩,?_⟩
  · intro t h x hx
    have ht' : t ∈ Ioo (-T) (2*T) := by constructor <;> linarith [h.1,h.2]
    have htime : (fun r => v r x) =ᶠ[𝓝 t] (fun r => reverseField w s y r x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
      exact he r (Ioo_subset_Icc_self hr) (closedBall_subset_closedBall (by linarith) hx)
    have hs' := hspace t h x hx
    have hder : backward v t x = backward (reverseField w s y) t x := by
      unfold backward
      rw [htime.deriv_eq,lap_congr hs']
    rw [hder,reverse_operator,norm_neg,gradSq_congr hs',shift_grad,hs'.eq_of_nhds]
    exact ⟨hi.op _ (hJ t h) _,hi.size _ (hJ t h) _⟩
  · intro t ht'
    have h : t ∈ Icc 0 T := by constructor <;> linarith [ht'.1,ht'.2]
    have hs' := Ioo_subset_Icc_self (hJ t h)
    have hx : EqOn (v t) (fun x => w (s-t) (y+x)) (ball 0 D) :=
      fun x hx => he t (hsub h) (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    have hsub' : ball k P ⊆ ball y D := by
      intro x h
      rw [mem_ball] at h ⊢
      unfold D
      linarith [dist_triangle x k y,dist_comm y k]
    have hc : ContinuousOn (w (s-t)) univ := by
      exact hi.sm.continuousOn.comp
        (show Continuous (fun x : Space => (s-t,x)) by fun_prop).continuousOn
        (fun _ _ => ⟨hs',trivial⟩)
    have he' : IntegrableOn (fun x => ‖w (s-t) x‖^2) (ball y D) volume :=
      (((continuousOn_univ.mp hc).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall y D)).mono_set ball_subset_closedBall
    rw [translated_energy (w := w) (s := s-t) (y := y) hx]
    exact (hi.lhs _ hs').trans (setIntegral_mono_set he'
      (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall fun _ => @hsub' _))
  · apply translated_energy
    intro x hx
    have h := he 0 (hsub ⟨le_rfl,ht.le⟩)
      (show x ∈ closedBall 0 (100*D+1) from
        ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    simpa [reverseField] using h

end Gaussian
end CriticalFlow
