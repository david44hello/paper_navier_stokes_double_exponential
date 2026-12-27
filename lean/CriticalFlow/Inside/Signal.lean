-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Persistence

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

lemma unit_inside {k : Site} {R : ℝ} (hr : 100 ≤ R) (hk : ‖point k‖ < R/4) :
    ball (point k) 3 ⊆ ball (0:Space) (3*R/4) := by
  intro y hy
  have h := dist_triangle y (point k) 0
  rw [dist_zero_right (point k)] at h
  rw [mem_ball] at hy ⊢
  linarith

lemma translation_cost {N C g : ℝ} (hn : 64 ≤ N) (hc : 0 < C)
    (hc' : C ≤ N) (hg : g ≤ N^20) :
    (C*√(scale N)*√g)^3 ≤ ((N^2)⁻¹)^3 := by
  have h : 2 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have he : √(scale N) = (N^100)⁻¹ := by
    rw [scale,show N^200 = (N^100)^2 by rw [← pow_mul],sqrt_inv,sqrt_sq (by positivity)]
  have hs : √g ≤ N^10 := sqrt_le_iff.mpr ⟨by positivity,by rw [← pow_mul]; exact hg⟩
  rw [he]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ N*(N^100)⁻¹*N^10 := by gcongr
    _ = (N^89)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) (power_grows h (by decide))

lemma signal_cost {N : ℝ} (hn : 64 ≤ N) (hv : ballVolume ≤ N) :
    4*(((N^2)⁻¹)^3 + ballVolume*(2*(N^2)⁻¹)^3) < N⁻¹ := by
  have hp : 0 < N := by linarith
  have h := power_grows (by linarith : 2 ≤ N) (by decide : 2 ≤ 5)
  have h' := mul_le_mul_of_nonneg_right hn hp.le
  field_simp
  nlinarith only [h,h',hv,hn]

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

/-- High cubic mass and an affordable Dirichlet integral force a large
spatial average of the corrected velocity somewhere in the unit ball. -/
theorem signal {N C : ℝ} (hn : 64 ≤ N) (hv : ballVolume ≤ N)
    (m : MollifierBounds C) (hc : C ≤ N)
    (f : Flow c U P A R) (hr : 2*c.B*(A/R) ≤ (N^3)⁻¹)
    {k : Site} (hk : ‖point k‖ < R/4)
    {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 0)
    (he : N⁻¹ ≤ expense (clipped f) k 0 z) (hg : localDir f k z ≤ N^20) :
    ∃ y ∈ ball (point k) 1, (N^2)⁻¹ ≤ ‖spatialAverage (f.V z) y (scale N)‖ := by
  have hp : 0 < N := by linarith
  have hR := f.data.hR100
  obtain ⟨hl,hl',_,_,_⟩ := small_scales hn
  have hs := unit_inside hR hk
  have hs' := hs.trans (ball_subset_ball (by linarith : 3*R/4 ≤ R))
  have hsub := (ball_subset_ball (by norm_num : (1:ℝ) ≤ 3)).trans hs
  have hsm := (Short.smooth_slice_contDiffOn f.data.V_smooth hz).mono (hs'.trans f.smaller)
  obtain ⟨hi,hb⟩ := m.translation _ _ _ hl hl' hsm
  let E := fun x => ‖f.V z x - spatialAverage (f.V z) x (scale N)‖^3
  let B := ball (point k) 1
  have hE : (∫ x in B, E x) ≤ ((N^2)⁻¹)^3 :=
    hb.trans (translation_cost hn m.pos hc hg)
  have hvol : volume.real B = ballVolume := by
    unfold B ballVolume
    rw [Short.volume_real_ball _ zero_le_one]
    ring
  have hconst : IntegrableOn (fun _ : Space => (2*(N^2)⁻¹)^3) B :=
    integrableOn_const measure_ball_lt_top.ne
  have hclip := (clipped_mass f hz).1
  rw [slice_expense f hz] at he
  by_contra! hsmall
  apply (signal_cost hn hv).not_ge
  calc
    N⁻¹ ≤ cubeMass (clipped f z) (unitCube k) := he
    _ ≤ cubeMass (clipped f z) B := setIntegral_mono_set hclip.integrableOn
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall (Counting.cube_ball _))
    _ ≤ ∫ x in B, 4 * (E x + (2*(N^2)⁻¹)^3) := by
      refine setIntegral_mono_on hclip.integrableOn ((hi.add hconst).const_mul 4)
        measurableSet_ball ?_
      intro x hx
      rw [clipped_eq f z (hsub hx)]
      have hd := (f.drift hz (hs' (ball_subset_ball (by norm_num : (1:ℝ) ≤ 3) hx))).trans hr
      have htri := norm_sub_norm_le (U z x) (f.V z x)
      rw [f.data.V_def,sub_add_cancel_left,norm_neg] at htri
      have h₁ := norm_sub_norm_le (f.V z x) (spatialAverage (f.V z) x (scale N))
      have h₂ : (N^3)⁻¹ ≤ (N^2)⁻¹ :=
        inv_anti₀ (by positivity) (power_grows (by linarith) (by decide))
      have hle : ‖U z x‖ ≤ ‖f.V z x - spatialAverage (f.V z) x (scale N)‖ + 2*(N^2)⁻¹ := by
        rw [← f.data.V_def] at htri
        linarith only [htri,hd,hsmall x hx,h₁,h₂]
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 3).trans
        (Short.cube_add_le (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi hconst,setIntegral_const,smul_eq_mul,hvol]
      exact mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) (by norm_num)

end Inside
end CriticalFlow
