-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.IntervalTransfer

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem expand_coords (y : Space) : ∑ i : Fin 3, y i • direction i = y := by
  ext i
  simp [direction,EuclideanSpace.single,Pi.single_apply]

theorem fderiv_le (f : Space → Space) (x y : Space) :
    ‖fderiv ℝ f x y‖ ≤ √(gradSq f x) * ‖y‖ := by
  have h : fderiv ℝ f x y = ∑ i : Fin 3, y i • dx f i x := by
    unfold dx
    simp only [← map_smul,← map_sum,expand_coords]
  rw [h]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,mul_comm ‖y _‖]
  rw [EuclideanSpace.norm_eq]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖dx f i x‖) (fun i => ‖y i‖)

theorem vortex_operator {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (law : VorticityEquation) (ho : IsOpen Ω) (hs : Solution u p Ω I)
    {s : ℝ} (ht : s ∈ interior I) {x : Space} (hx : x ∈ Ω) :
    ‖forwardHeat (vorticity u) s x‖ ≤
      √(gradSq (u s) x) * ‖vorticity u s x‖ +
      √(gradSq (vorticity u s) x) * ‖u s x‖ := by
  rw [(law u p Ω I ho hs).2 s ht x hx]
  exact (norm_sub_le _ _).trans (add_le_add (fderiv_le _ _ _) (fderiv_le _ _ _))

theorem smooth_second {u : Velocity} {p : Pressure} {Ω : Set Space} {I : Set ℝ}
    (ho : IsOpen Ω) (hs : Solution u p Ω I)
    {s : ℝ} (ht : s ∈ I) {x : Space} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fderiv ℝ (u s)) x := by
  have h : ContDiffOn ℝ ∞ (u s) Ω :=
    hs.velocity.comp (show ContDiff ℝ ∞ (fun y : Space => (s,y)) by fun_prop).contDiffOn
      (fun y hy => ⟨ht,hy⟩)
  exact ((h.contDiffAt (ho.mem_nhds hx)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)

theorem data_of_interval (law : VorticityEquation)
    {u : Velocity} {p : Pressure} {k : Site} {P start s₁ s₂ : ℝ}
    (hs : Solution u p univ (Icc s₁ s₂)) (hi : sourceInterval u k P start s₁ s₂) :
    Gaussian.IntervalData (vorticity u) (point k) P s₁ s₂ where
  sm := (law _ _ _ _ isOpen_univ hs).1
  lhs s h := (hi.2.2.2 s h).2
  size s h x := by
    have h' := Ioo_subset_Icc_self h
    have hsize := (hi.2.2.2 s h').1 x
    have hder := smooth_second isOpen_univ hs h' (mem_univ x)
    unfold vorticity
    unfold jet at hsize
    linarith [curl_norm (u s) x,curl_grad_norm hder,norm_nonneg (u s x),
      sqrt_nonneg (gradSq (u s) x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
  op s h x := by
    have hsize := (hi.2.2.2 s (Ioo_subset_Icc_self h)).1 x
    have h1 : √(gradSq (u s) x) ≤ P := by
      unfold jet at hsize
      linarith [norm_nonneg (u s x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
    have h2 : ‖u s x‖ ≤ P := by
      unfold jet at hsize
      linarith [sqrt_nonneg (gradSq (u s) x),norm_nonneg (iteratedFDeriv ℝ 2 (u s) x)]
    apply (vortex_operator law isOpen_univ hs (by rwa [interior_Icc]) (mem_univ x)).trans
    rw [mul_add,mul_comm (√(gradSq (vorticity u s) x))]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _))

/-- Formula (2.9), from Tao 4.3 and standard smooth extension and vorticity calculus. -/
theorem transfer (tao : Tao43) (ext : SmoothExtension) (law : VorticityEquation) : Transfer := by
  obtain ⟨C,hC,H⟩ := Gaussian.interval_transfer tao ext
  refine ⟨C,hC,?_⟩
  intro u p k P s t₁ t₂ hp hsol hi
  exact H _ _ _ _ _ hp hi.2.2.1 (data_of_interval law hsol hi)

end CriticalFlow
