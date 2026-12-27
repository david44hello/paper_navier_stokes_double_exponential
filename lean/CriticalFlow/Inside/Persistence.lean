-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Evolution

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

def scale (Z : ℝ) := (Z^200)⁻¹
def delay (Z : ℝ) := (Z^1000)⁻¹
def floorMass (Z : ℝ) := (Z^610)⁻¹

lemma small_scales {Z : ℝ} (hz : 64 ≤ Z) :
    0 < scale Z ∧ scale Z ≤ 1/4 ∧ 0 < delay Z ∧ delay Z ≤ 1/4 ∧
    4*(Z^3)⁻¹ ≤ (Z^2)⁻¹ := by
  have h : 2 ≤ Z := by linarith
  have hp : 0 < Z := by linarith
  unfold scale delay
  rw [one_div]
  refine ⟨by positivity,inv_anti₀ (by norm_num) ((show 4 ≤ Z by linarith).trans
    (grow h (by decide))),by positivity,inv_anti₀ (by norm_num)
    ((show 4 ≤ Z by linarith).trans (grow h (by decide))),?_⟩
  field_simp
  linarith

lemma variation_cost {Z A M : ℝ} (hz : 64 ≤ Z) (ha : 2 ≤ A) (ha' : A ≤ Z)
    (_hm : 0 < M) (hm' : M ≤ Z) :
    M*A^2/(scale Z)^3*delay Z ≤ (Z^3)⁻¹ := by
  have h : 2 ≤ Z := by linarith
  have hp : 0 < Z := by linarith
  have ha₀ : 0 < A := by linarith
  unfold scale delay
  calc
    _ ≤ Z*Z^2/((Z^200)⁻¹)^3*(Z^1000)⁻¹ := by gcongr
    _ = (Z^397)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) (power_grows h (by decide))

lemma jensen_cost {Z : ℝ} (hz : 64 ≤ Z) (hb : bumpUpperConst ≤ Z) :
    floorMass Z ≤ ((Z^3)⁻¹ ^ 3 / bumpUpperConst) * scale Z ^ 3 := by
  have hp : 0 < Z := by linarith
  have h := bumpUpperConst_pos
  unfold scale floorMass
  field_simp
  exact hb

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

lemma Flow.smaller (f : Flow c U P A R) : ball (0:Space) R ⊆ ball 0 (2*R) :=
  ball_subset_ball (by linarith [f.data.hR100])

lemma Flow.compare (f : Flow c U P A R) {l t : ℝ} {y : Space} (ht : t ∈ Icc (-1:ℝ) 0)
    (hl : 0 < l) (hy : closedBall y l ⊆ ball (0:Space) R) :
    ‖spatialAverage (f.V t) y l - spatialAverage (U t) y l‖ ≤ 2*c.B*(A/R) := by
  have hsub := hy.trans f.smaller
  have hv := (Short.smooth_slice_contDiffOn f.data.V_smooth ht).continuousOn.mono hsub
  have hu := (Short.smooth_slice_contDiffOn f.data.sol.velocity ht).continuousOn.mono hsub
  have hb := (Short.smooth_slice_contDiffOn f.data.b_smooth ht).continuousOn.mono hsub
  have hB := c.bpos
  have hA : 0 < A := by linarith [f.data.hA]
  have hR : 0 < R := by linarith [f.data.hR100]
  have he : spatialAverage (f.V t) y l - spatialAverage (U t) y l =
      spatialAverage (f.b t) y l := by
    unfold spatialAverage
    rw [← integral_sub (integrable_spatialKernel_smul hl hv) (integrable_spatialKernel_smul hl hu)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [f.data.V_def,smul_add,add_sub_cancel_left]
  rw [he]
  exact norm_spatialAverage_le hl (by positivity) hb
    (fun _ hx => f.drift ht (hy (ball_subset_closedBall hx)))

theorem persist {Z M : ℝ} (hz : 64 ≤ Z) (hb : bumpUpperConst ≤ Z)
    (hm : 0 < M) (hm' : M ≤ Z) (var : Variation c M)
    (f : Flow c U P A R) (ha : A ≤ Z) (hr : 2*c.B*(A/R) ≤ (Z^3)⁻¹)
    {y : Space} (hy : closedBall y (scale Z) ⊆ ball (0:Space) R)
    {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 0)
    (havg : (Z^2)⁻¹ ≤ ‖spatialAverage (f.V s) y (scale Z)‖)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0) (h : |s-t| ≤ delay Z)
    {b : ℝ} (hb₀ : 0 ≤ b) (hb' : b ≤ (Z^3)⁻¹) :
    floorMass Z ≤ ∫ x in ball y (scale Z), excess (U t) b x ^ 3 := by
  obtain ⟨hl,_,_,_,h₁⟩ := small_scales hz
  have hd := (f.compare ht hl hy).trans hr
  have h₂ := (var f hl hy s hs t ht).trans ((mul_le_mul_of_nonneg_left h
    (by positivity)).trans (variation_cost hz f.data.hA ha hm hm'))
  have h₃ := (norm_sub_norm_le _ _).trans h₂
  have h₄ := (norm_sub_norm_le _ _).trans hd
  have hp : 0 < Z := by linarith
  have hu := (Short.smooth_slice_contDiffOn f.data.sol.velocity ht).continuousOn.mono
    (hy.trans f.smaller)
  exact (jensen_cost hz hb).trans (jensen_excess_slice hl hb₀ (by positivity) hu
    (by linarith only [havg,h₁,h₃,h₄,hb']))

end Inside
end CriticalFlow
