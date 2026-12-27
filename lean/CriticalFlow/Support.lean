-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Pairing

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def partialX (v : ℝ → Space → E) (i : Fin 3) (t : ℝ) := dx (v t) i

theorem space_direction {v : ℝ → Space → E} (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (i : Fin 3) : Function.uncurry (partialX v i) =
    fun z => fderiv ℝ (Function.uncurry v) z (0,direction i) := by
  funext ⟨t,x⟩
  have h₁ := (hv.differentiable (by simp) (t,x)).hasFDerivAt
  have h₂ := h₁.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact DFunLike.congr_fun h₂.fderiv (direction i)

theorem smooth_partial {v : ℝ → Space → E} (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (partialX v i)) := by
  rw [space_direction hv]
  exact (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem compact_partial {v : ℝ → Space → E} (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (hc : HasCompactSupport (Function.uncurry v)) (i : Fin 3) :
    HasCompactSupport (Function.uncurry (partialX v i)) := by
  rw [space_direction hv]
  exact hc.fderiv_apply ℝ (0,direction i)

theorem smooth_backward {v : ℝ → Space → E} (hv : ContDiff ℝ ∞ (Function.uncurry v)) :
    ContDiff ℝ ∞ (Function.uncurry (backward v)) :=
  (smooth_dt hv).add (ContDiff.sum (fun i _ => smooth_partial (smooth_partial hv i) i))

theorem compact_backward {v : ℝ → Space → E} (hv : ContDiff ℝ ∞ (Function.uncurry v))
    (hc : HasCompactSupport (Function.uncurry v)) :
    HasCompactSupport (Function.uncurry (backward v)) := by
  rw [hasCompactSupport_iff_eventuallyEq]
  have hk (i : Fin 3) := hasCompactSupport_iff_eventuallyEq.mp
    (compact_partial (smooth_partial hv i) (compact_partial hv hc i) i)
  filter_upwards [eventually_all.mpr hk,hasCompactSupport_iff_eventuallyEq.mp (compact_dt hv hc)]
    with z hz ht
  change dt v z.1 z.2 + ∑ i, partialX (partialX v i) i z.1 z.2 = 0
  have hz' (i) : partialX (partialX v i) i z.1 z.2 = 0 := hz i
  rw [Finset.sum_eq_zero (fun i _ => hz' i),add_zero]
  exact ht

theorem smooth_intensity {φ : Pressure} (hφ : ContDiff ℝ ∞ (Function.uncurry φ)) :
    ContDiff ℝ ∞ (Function.uncurry (intensity φ)) := by
  have he : Function.uncurry (intensity φ) = fun z : ℝ × Space =>
      dt φ z.1 z.2 - (∑ i, partialX (partialX φ i) i z.1 z.2) -
      ∑ i, (partialX φ i z.1 z.2)^2 := by
    funext z
    simp only [Function.uncurry_def,intensity,gradient_sq]
    rfl
  rw [he]
  exact ((smooth_dt hφ).sub (ContDiff.sum
    (fun i _ => smooth_partial (smooth_partial hφ i) i))).sub
      (ContDiff.sum (fun i _ => (smooth_partial hφ i).pow 2))

namespace Slab

theorem finite_pairs {w : Velocity} {φ : Pressure} (S : ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry w)) :
    FiniteIntegral S (principal w φ) ∧ FiniteIntegral S (residual w φ) ∧
    FiniteIntegral S (squareTerm w φ) := by
  have hd := smooth_partial hw
  have hh : ContDiff ℝ ∞ (fun z : ℝ × Space => hessianPair (φ z.1) (w z.1) z.2) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (smooth_partial (smooth_partial hg i) j).mul ((hd i).inner ℝ (hd j))
  have hgrad : ContDiff ℝ ∞ (fun z : ℝ × Space => gradSq (w z.1) z.2) :=
    ContDiff.sum fun i _ => (hd i).norm_sq ℝ
  have hv := smooth_intensity hg
  have hp : Continuous (Function.uncurry (principal w φ)) :=
    ((((smooth_backward hv).div_const 2).mul (hw.norm_sq ℝ)).add
      (contDiff_const.mul hh)).continuous.mul hg.exp.continuous
  have hr : Continuous (Function.uncurry (residual w φ)) :=
    ((smooth_backward hw).norm_sq ℝ).continuous.mul hg.exp.continuous
  have hs : Continuous (Function.uncurry (squareTerm w φ)) :=
    (((contDiff_const.mul hgrad).add (hv.mul (hw.norm_sq ℝ))).add
      (contDiff_const.mul (hw.inner ℝ (smooth_backward hw)))).continuous.mul hg.exp.continuous
  have hk (i : Fin 3) := hasCompactSupport_iff_eventuallyEq.mp (compact_partial hw hc i)
  have hout := (hasCompactSupport_iff_eventuallyEq.mp hc).and (eventually_all.mpr hk)
  refine ⟨finite_of_compact hp ?_,finite_of_compact hr ?_,finite_of_compact hs ?_⟩
  · rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hout] with z hz
    have hwz : w z.1 z.2 = 0 := hz.1
    have hdz (i) : dx (w z.1) i z.2 = 0 := hz.2 i
    simp [Function.uncurry_def,principal,hessianPair,hwz,hdz]
  · exact HasCompactSupport.mul_right (f' := fun z : ℝ × Space => Real.exp (φ z.1 z.2))
      (compact_sq (compact_backward hw hc))
  · rw [hasCompactSupport_iff_eventuallyEq]
    filter_upwards [hout] with z hz
    have hwz : w z.1 z.2 = 0 := hz.1
    have hdz (i) : dx (w z.1) i z.2 = 0 := hz.2 i
    simp [Function.uncurry_def,squareTerm,squareDensity,gradSq,hwz,hdz]

end Slab
end CriticalFlow
