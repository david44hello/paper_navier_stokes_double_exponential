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

lemma cube_excess {v : Space → Space} {b l : ℝ} {y : Space}
    (hc : ContinuousOn v (closedBall y l)) :
    (excessNorm v b (ball y l))^3 = ∫ z in ball y l, excess v b z^3 := by
  have hh : ContinuousOn (excess v b) (closedBall y l) :=
    (hc.norm.sub continuousOn_const).sup continuousOn_const
  have hn (z) : 0 ≤ excess v b z := le_max_right _ _
  have he (z) : ‖excess v b z‖ = excess v b z := norm_of_nonneg (hn z)
  have hi : IntegrableOn (fun z => excess v b z^3) (ball y l) := ((hh.pow 3).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall (μ := volume)
  have hm : MemLp (excess v b) 3 (volume.restrict (ball y l)) := by
    rw [← integrable_norm_rpow_iff ((hh.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) (by norm_num) (by norm_num)]
    simpa [he,IntegrableOn] using hi
  unfold excessNorm
  rw [← toReal_eLpNorm,MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hm]
  have hn' : 0 ≤ ∫ z in ball y l, excess v b z^3 := integral_nonneg fun z => pow_nonneg (hn z) _
  norm_num [he]
  rw [ENNReal.toReal_ofReal (by positivity),← rpow_natCast _ 3,← rpow_mul hn']
  norm_num

lemma mean_cost {A N C Q : ℝ} (hn : 64 ≤ N) (hc : 1 ≤ C) (hc' : C ≤ N)
    (ha : 2 ≤ A) (ha' : A ≤ N) (hq : N^4000 ≤ Q) :
    C*(C*A/Q) ≤ (N^3)⁻¹ := by
  have hp : 0 < N := by linarith
  have hp' : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have ha₀ : 0 < A := by linarith
  have hc₀ : 0 < C := by linarith
  calc
    _ ≤ N*(N*N/N^4000) := by gcongr
    _ = (N^3997)⁻¹ := by field_simp
    _ ≤ _ := inv_anti₀ (by positivity) (power_grows (by linarith) (by decide))

lemma spin_cost {N K Q e : ℝ} (hn : 64 ≤ N) (hk : K ≤ N)
    (hq : N^4000 ≤ Q) (he : 0 ≤ e) (hl : floorMass N ≤ K * √e) : Q⁻¹ ≤ e := by
  have hp : 0 < N := by linarith
  have hh : (N^611)⁻¹ ≤ √e := by
    rw [show (N^611)⁻¹ = floorMass N/N by unfold floorMass; field_simp,div_le_iff₀ hp,mul_comm]
    exact hl.trans (mul_le_mul_of_nonneg_right hk (sqrt_nonneg _))
  calc
    _ ≤ (N^1222)⁻¹ :=
      inv_anti₀ (by positivity) ((power_grows (by linarith) (by decide)).trans hq)
    _ = ((N^611)⁻¹)^2 := by rw [inv_pow,← pow_mul]
    _ ≤ (√e)^2 := pow_le_pow_left₀ (by positivity) hh _
    _ = e := sq_sqrt he

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

theorem source_spin {N C Q : ℝ} (hn : 64 ≤ N) (T : PotentialFacts C)
    (hc : C ≤ N) (hC : C*(C+C^3) ≤ N) (hq : N^4000 ≤ Q) (hr : 4*Q ≤ R)
    (f : Flow c U P A R) (ha : A ≤ N)
    {k : Site} (hk : ‖point k‖ < R/4) {y : Space} (hy : y ∈ ball (point k) 1)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 0)
    (hl : floorMass N ≤ ∫ x in ball y (scale N), excess (U t) ((N^3)⁻¹) x ^ 3) :
    Q⁻¹ ≤ energy (curl (U t)) (ball (point k) Q) := by
  have hn' : 2 ≤ N := by linarith
  have hq' : 4 ≤ Q := (by linarith : 4 ≤ N).trans ((grow hn' (by decide)).trans hq)
  have hR := f.data.hR100
  have hsub : closedBall (point k) Q ⊆ ball (0:Space) (2*R) := by
    intro z hz
    have h := dist_triangle z (point k) 0
    rw [dist_zero_right (point k)] at h
    rw [mem_closedBall] at hz
    rw [mem_ball]
    linarith
  have hsub' := ball_subset_closedBall.trans hsub
  have hball : closedBall y (scale N) ⊆ ball (point k) 2 := by
    intro z hz
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle z y (point k),mem_closedBall.mp hz,(small_scales hn).2.1]
  have hu := Short.smooth_slice_contDiffOn f.data.sol.velocity ht
  have hd := f.data.sol.solenoidal t ht
  have hi := ((hu.continuousOn.mono hsub).integrableOn_compact
    (isCompact_closedBall _ _) (μ := volume)).mono_set ball_subset_closedBall
  have hw := (T.vector _ _ _ hu hd).1
  have hj := (((hw.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
    (isCompact_closedBall _ _) (μ := volume)).mono_set ball_subset_closedBall
  obtain ⟨h₁,h₂⟩ := f.data.crit t ht
  have hm := T.three k Q _ (by linarith) (h₁.mono_set hsub') A (by linarith [f.data.hA])
    ((setIntegral_mono_set h₁ (Eventually.of_forall fun _ => by positivity)
      (Eventually.of_forall hsub')).trans h₂)
  have hmean := (mul_le_mul_of_nonneg_left hm (zero_le_one.trans T.one)).trans
    (mean_cost hn T.one hc f.data.hA ha hq)
  have he := excess_spin T hq' (hu.mono hsub') hi hj (fun _ hz => hd _ (hsub' hz))
    measurableSet_ball (ball_subset_closedBall.trans hball) hmean
  have hcont := hu.continuousOn.mono (hball.trans
    ((ball_subset_ball (by linarith : 2 ≤ Q)).trans hsub'))
  rw [← cube_excess hcont] at hl
  have hb : floorMass N ≤ excessNorm (U t) ((N^3)⁻¹) (ball y (scale N)) :=
    excess_threshold (hn'.trans (grow hn' (by decide : 1 ≤ 610))) hl
  exact spin_cost hn hC hq (integral_nonneg fun _ => sq_nonneg _) (hb.trans he)

end Inside
end CriticalFlow
