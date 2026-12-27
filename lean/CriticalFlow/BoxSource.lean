-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BoxCost

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

def boxField (u : Velocity) (k : Site) (τ : ℝ) :=
  reverseField (vorticity u) τ (base k)

theorem source_integral {u : Velocity} {P s τ C t₃ t₄ : ℝ} {k : Site}
    (hp : 4 ≤ P) (hc : 1 ≤ C) (h₃ : s + P⁻¹ ≤ t₃) (h₄ : t₄ ≤ τ)
    (hlen : P^(-C) ≤ t₄-t₃)
    (hs : smooth (vorticity u) univ (Icc s τ))
    (hlow : ∀ y : Space, ∀ t ∈ Icc t₃ t₄,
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
  have hv' : smooth (boxField u k τ) univ J := by
    refine smooth_reverse hs ?_ (fun _ _ => trivial)
    intro t ht
    constructor <;> linarith [ht.1,ht.2,inv_pos.mpr hp']
  have hi := ball_time_integrable isCompact_Icc hv' x 1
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
      have hz := hlow y (τ-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      rw [hd] at hz
      change e ≤ energy (fun z => curl (u (τ-t)) (base k+z)) (ball x 1)
      rw [shifted_ball]
      exact hz
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall (fun _ =>
      integral_nonneg (fun _ => sq_nonneg _))) (Eventually.of_forall fun _ => @hsub _)

/-- All possible last cubes use the same margin and transfer distance. -/
theorem slab_params {P a : ℝ} (hp : 4 ≤ P) (ha : 100*(1+(10*P)^2) ≤ a) :
    0 < P⁻¹ ∧ P⁻¹ ≤ 1/2 ∧ 4 ≤ 40*P ∧ 20 ≤ P⁻¹*(40*P) ∧ 40*P ≤ P⁻¹*a/4 := by
  have hp' : 0 < P := by linarith
  refine ⟨by positivity,?_,by linarith,?_,?_⟩
  · field_simp
    linarith
  · field_simp
    norm_num
  · field_simp
    nlinarith

end Propagation
end CriticalFlow
