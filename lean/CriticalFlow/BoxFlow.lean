-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Vorticity
public import CriticalFlow.Selection

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

def base (k : Site) := point k + (40:ℝ) • direction 0

/-- The last box sees small original velocity and bounded derivatives
throughout the regular slab, including its unit neighborhood. -/
theorem good_region {u : Velocity} {μ P s a : ℝ} {D : Finset Site} {k : Site} {J : Set ℝ}
    (he : epoch u J μ P s D) (hc : clearBox D k a)
    {t : ℝ} (ht : t ∈ J) (hs : s ≤ t)
    {x z : Space} (hz : z ∈ closure (box a)) (hx : dist x (shifted (point k) z) ≤ 1) :
    ‖u t x‖ ≤ μ ∧ √(gradSq (u t) x) + jet u 2 t x ≤ P := by
  refine he.2.2.2.2.1 t ht hs x ?_
  intro l hl y hy
  have h := hc z hz l hl y hy
  rw [dist_comm] at hx
  linarith [dist_triangle (shifted (point k) z) x y]

theorem reverse_slab {u : Velocity} {p : Pressure} {μ P s a b τ : ℝ}
    {D : Finset Site} {k : Site} {J : Set ℝ}
    (he : epoch u J μ P s D) (hc : clearBox D k a)
    (hI : Icc s τ ⊆ J) (hμ : μ ≤ b) (hp : 0 ≤ P)
    (hu : Solution u p univ J) (law : VorticityEquation) :
    inSlab (reverseField (vorticity u) τ (base k)) (τ-s) (10*P) a b := by
  have htime : ∀ t ∈ Icc (0:ℝ) (τ-s), τ-t ∈ J := by
    intro t ht
    exact hI ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hv := (law _ _ _ _ isOpen_univ hu).1
  refine ⟨smooth_reverse hv htime (fun _ _ => trivial),?_⟩
  intro t ht x hx
  let y := base k + x
  have ht' : τ-t ∈ Ioo s τ := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hJ := hI (Ioo_subset_Icc_self ht')
  have hJ' : τ-t ∈ interior J :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds ht')
      (Ioo_subset_Icc_self.trans hI))
  have hnear : dist y (shifted (point k) x) ≤ 1 := by
    change dist y y ≤ 1
    simp
  obtain ⟨h₁,h₂⟩ := good_region he hc hJ ht'.1.le (subset_closure hx) hnear
  have h₃ := smooth_second isOpen_univ hu hJ (mem_univ y)
  have h₄ : √(gradSq (u (τ-t)) y) ≤ P := by
    unfold jet at h₂
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (u (τ-t)) y)]
  rw [reverse_operator,norm_neg,shift_grad]
  change ‖forwardHeat (vorticity u) (τ-t) y‖ ≤
    b * √(gradSq (vorticity u (τ-t)) y) + 10*P*‖vorticity u (τ-t) y‖ ∧
    ‖vorticity u (τ-t) y‖ + √(gradSq (vorticity u (τ-t)) y) ≤ 10*P
  constructor
  · apply (vortex_operator law isOpen_univ hu hJ' (mem_univ y)).trans
    rw [add_comm,mul_comm (√(gradSq (vorticity u (τ-t)) y))]
    exact add_le_add (mul_le_mul_of_nonneg_right (h₁.trans hμ) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · unfold vorticity
    unfold jet at h₂
    linarith [curl_grad_norm h₃,curl_norm (u (τ-t)) y, sqrt_nonneg (gradSq (u (τ-t)) y)]

theorem shifted_ball (f : Space → Space) (x y : Space) (r : ℝ) :
    energy (fun z => f (x+z)) (ball y r) = energy f (ball (x+y) r) := by
  rw [← energy_shift (fun z => f (x+z)) y r, ← energy_shift f (x+y) r]
  simp [add_assoc]

theorem ball_time_integrable {v : Velocity} {I : Set ℝ}
    (hI : IsCompact I) (hv : smooth v univ I) (y : Space) (r : ℝ) :
    IntegrableOn (fun t => energy (v t) (ball y r)) I volume := by
  let F : Pressure := fun t x => ‖v t x‖^2
  have hc : ContinuousOn (Function.uncurry F) (I ×ˢ (closedBall y r)) :=
    (hv.continuousOn.norm.pow 2).mono (prod_mono Subset.rfl (subset_univ _))
  have h : Integrable (Function.uncurry F) ((volume.restrict I).prod
      (volume.restrict (ball y r))) := by
    rw [Measure.prod_restrict]
    exact (hc.integrableOn_compact (hI.prod (isCompact_closedBall y r))).mono_set
      (prod_mono Subset.rfl ball_subset_closedBall)
  exact h.integral_prod_left

end Propagation
end CriticalFlow
