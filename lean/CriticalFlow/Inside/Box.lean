-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Transfer

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

theorem good_region {u : Velocity} {μ P s a : ℝ} {D : Finset Site} {k : Site} {R : ℝ}
    (he : EpochAt u R μ P s D) (hc : clearBox D k a)
    {t : ℝ} (ht : t ∈ Icc s 0)
    {x z : Space} (hmem : x ∈ ball (0:Space) R) (hz : z ∈ closure (box a)) (hx : dist x (shifted (point k) z) ≤ 1) :
    ‖u t x‖ ≤ μ ∧ √(gradSq (u t) x) + jet u 2 t x ≤ P := by
  refine he.good t ht x hmem ?_
  intro l hl y hy
  have h := hc z hz l hl y hy
  rw [dist_comm] at hx
  linarith [dist_triangle (shifted (point k) z) x y]

theorem reverse_slab {u : Velocity} {p : Pressure} {μ P s a b τ : ℝ}
    {D : Finset Site} {k : Site} {R : ℝ}
    (he : EpochAt u R μ P s D) (hc : clearBox D k a)
    (hI : Icc s τ ⊆ Icc s 0)
    (hbox : ∀ z ∈ closure (box a), shifted (point k) z ∈ ball 0 R) (hμ : μ ≤ b) (hp : 0 ≤ P)
    (hu : Solution u p (ball 0 R) (Icc s 0)) (law : VorticityEquation) :
    inSlab (reverseField (vorticity u) τ (base k)) (τ-s) (10*P) a b := by
  have htime : ∀ t ∈ Icc (0:ℝ) (τ-s), τ-t ∈ Icc s 0 := by
    intro t ht
    exact hI ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hv := (law _ _ _ _ isOpen_ball hu).1
  refine ⟨smooth_reverse hv htime hbox,?_⟩
  intro t ht x hx
  let y := base k + x
  have ht' : τ-t ∈ Ioo s τ := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hJ := hI (Ioo_subset_Icc_self ht')
  have hJ' : τ-t ∈ interior (Icc s 0) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (isOpen_Ioo.mem_nhds ht')
      (Ioo_subset_Icc_self.trans hI))
  have hnear : dist y (shifted (point k) x) ≤ 1 := by
    change dist y y ≤ 1
    simp
  have hy : y ∈ ball (0:Space) R := hbox x (subset_closure hx)
  obtain ⟨h₁,h₂⟩ := good_region he hc hJ hy (subset_closure hx) hnear
  have h₃ := smooth_second isOpen_ball hu hJ hy
  have h₄ : √(gradSq (u (τ-t)) y) ≤ P := by
    unfold jet at h₂
    linarith [norm_nonneg (iteratedFDeriv ℝ 2 (u (τ-t)) y)]
  rw [reverse_operator,norm_neg,shift_grad]
  change ‖forwardHeat (vorticity u) (τ-t) y‖ ≤
    b * √(gradSq (vorticity u (τ-t)) y) + 10*P*‖vorticity u (τ-t) y‖ ∧
    ‖vorticity u (τ-t) y‖ + √(gradSq (vorticity u (τ-t)) y) ≤ 10*P
  constructor
  · apply (vortex_operator law isOpen_ball hu hJ' hy).trans
    rw [add_comm,mul_comm (√(gradSq (vorticity u (τ-t)) y))]
    exact add_le_add (mul_le_mul_of_nonneg_right (h₁.trans hμ) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · unfold vorticity
    unfold jet at h₂
    linarith [curl_grad_norm h₃,curl_norm (u (τ-t)) y, sqrt_nonneg (gradSq (u (τ-t)) y)]

theorem source_integral {u : Velocity} {P s τ C t₃ t₄ R : ℝ} {k : Site}
    (hp : 4 ≤ P) (hc : 1 ≤ C) (h₃ : s + P⁻¹ ≤ t₃) (h₄ : t₄ ≤ τ)
    (hlen : P^(-C) ≤ t₄-t₃)
    (hs : smooth (vorticity u) (ball 0 R) (Icc s τ))
    (hfit : closedBall (target k P) (largeBall k P) ⊆ ball 0 R)
    (hlow : ∀ y : Space, closedBall y (100*(2+P+dist y (point k))+1) ⊆ ball 0 R → ∀ t ∈ Icc t₃ t₄,
      exp (-C*(2+P+dist y (point k))^C) ≤ energy (curl (u t)) (ball y 1)) :
    exp (-sourceCost C P) ≤
      ∫ t in Icc 0 (τ-s-P⁻¹), energy (boxField u k τ t) (ball ((40*P) • direction 0) 1) := by
  let I := Icc (τ-t₄) (τ-t₃)
  let J := Icc 0 (τ-s-P⁻¹)
  let x := (40*P) • direction 0
  let y := base k + x
  have hp' : 0 < P := by linarith
  have hl : t₃ ≤ t₄ := by linarith [rpow_pos_of_pos hp' (-C)]
  have hsub : I ⊆ J := by
    intro t h
    constructor <;> linarith [h.1,h.2]
  have hv' : smooth (boxField u k τ) (closedBall x 1) J := by
    have h₀ (z : Space) (hz : z ∈ closedBall x 1) : base k + z ∈ ball (0:Space) R := by
      apply hfit
      rw [mem_closedBall,target,dist_add_left]
      have h : dist z x ≤ 1 := mem_closedBall.mp hz
      apply h.trans
      unfold largeBall
      have := dist_nonneg (x := target k P) (y := point k)
      linarith
    refine smooth_reverse hs ?_ h₀
    intro t ht
    constructor <;> linarith [ht.1,ht.2,inv_pos.mpr hp']
  have hi : IntegrableOn (fun t => energy (boxField u k τ t) (ball x 1)) J volume := by
    have h : Integrable (fun z : ℝ × Space => ‖boxField u k τ z.1 z.2‖^2)
        ((volume.restrict J).prod (volume.restrict (ball x 1))) := by
      rw [Measure.prod_restrict]
      exact ((hv'.continuousOn.norm.pow 2).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall x 1))).mono_set
          (prod_mono Subset.rfl ball_subset_closedBall)
    exact h.integral_prod_left
  have hd : dist y (point k) = 40+40*P := transfer_distance k (by positivity)
  let e := exp (-C*(2+P+(40+40*P))^C)
  calc
    _ ≤ P^(-C) * e := source_lower hp hc
    _ ≤ ∫ _t in I, e := by
      rw [setIntegral_const,smul_eq_mul,volume_real_Icc_of_le (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ ≤ ∫ t in I, energy (boxField u k τ t) (ball x 1) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hi.mono_set hsub) measurableSet_Icc ?_
      intro t ht
      have hz := hlow y hfit (τ-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      rw [hd] at hz
      change e ≤ energy (fun z => curl (u (τ-t)) (base k+z)) (ball x 1)
      rw [shifted_ball]
      exact hz
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall (fun _ =>
      integral_nonneg (fun _ => sq_nonneg _))) (Eventually.of_forall fun _ => @hsub _)



end Inside
end CriticalFlow
