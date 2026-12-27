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

lemma mark_gap {Y W N : ℝ} (hy : 64 ≤ Y) (hw : 0 < W) (hW : 625*W*8 ≤ Y)
    (hn : Y^2000 ≤ N) : hitCost W N < delay Y * floorMass Y := by
  have hp : 0 < Y := by linarith
  have h : 2 ≤ Y := by linarith
  have hn' := lt_of_lt_of_le (by positivity : 0 < Y^2000) hn
  unfold hitCost delay floorMass
  calc
    _ = 625*W*8/N := by ring
    _ ≤ Y / Y^2000 := by gcongr
    _ = (Y^1999)⁻¹ := by field_simp
    _ < (Y^1610)⁻¹ := (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ (by linarith) (by decide))
    _ = _ := by rw [← mul_inv, ← pow_add]

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

lemma high_average {Y μ : ℝ} (hy : 64 ≤ Y) (hμ : 4/Y ≤ μ)
    (f : Flow c U P A R) (hr : 2*c.B*(A/R) ≤ (Y^3)⁻¹)
    {x : Space} (hx : x ∈ ball (0:Space) (R/4))
    {σ : ℝ} (hσ : σ ∈ Icc (-1:ℝ) 0)
    (hg : ∀ y ∈ ball x 1, SizeBound U σ y ≤ Y^121) (hh : μ < ‖U σ x‖) :
    (Y^2)⁻¹ ≤ ‖spatialAverage (f.V σ) x (scale Y)‖ := by
  have hp : 0 < Y := by linarith
  have h₂ : 2 ≤ Y := by linarith
  obtain ⟨hl,hl',_,_,_⟩ := small_scales hy
  have hsub := fits f.data.hR100 (ball_subset_ball
    (by linarith [f.data.hR100] : R/4 ≤ R/2) hx) (by linarith : scale Y ≤ 1)
  have hu := Short.smooth_slice_contDiffOn f.data.sol.velocity hσ
  have hu' := hsub.trans f.smaller
  have h₁ := norm_spatialAverage_sub_le hl (by positivity : 0 ≤ Y^121)
    (hu.continuousOn.mono hu') (fun z hz =>
      (hu.contDiffAt (isOpen_ball.mem_nhds (hu' (ball_subset_closedBall hz)))).differentiableAt
        (by simp)) (by
          intro y hy'
          have h := hg y (ball_subset_ball (by linarith : scale Y ≤ 1) hy')
          unfold SizeBound jet at h
          linarith [norm_nonneg (U σ y),norm_nonneg (iteratedFDeriv ℝ 2 (U σ) y)])
  have h₂' := (f.compare hσ hl hsub).trans hr
  have h₃ : Y^121 * scale Y ≤ Y⁻¹ := by
    unfold scale
    rw [show Y^121 * (Y^200)⁻¹ = (Y^79)⁻¹ by field_simp]
    exact inv_anti₀ hp (grow h₂ (by decide))
  rw [norm_sub_rev] at h₁ h₂'
  rw [div_eq_mul_inv] at hμ
  have h₄ : (Y^2)⁻¹ ≤ Y⁻¹ := inv_anti₀ hp (grow h₂ (by decide))
  have h₅ : (Y^3)⁻¹ ≤ Y⁻¹ := inv_anti₀ hp (grow h₂ (by decide))
  linarith only [hμ,hh,(norm_sub_norm_le _ _).trans h₁,(norm_sub_norm_le _ _).trans h₂',
    h₃,h₄,h₅,inv_pos.mpr hp]

theorem clear_velocity {Y M W N μ s : ℝ} (hy : 64 ≤ Y) (hμ : 4/Y ≤ μ)
    (hb : bumpUpperConst ≤ Y) (hm : 0 < M) (hm' : M ≤ Y) (var : Variation c M)
    (hw : 0 < W) (hW : 625*W*8 ≤ Y) (hrow : Counting.RowBound W)
    (hn : Y^2000 ≤ N)
    (f : Flow c U P A R) (ha : A ≤ Y) (hr : 2*c.B*(A/R) ≤ (Y^3)⁻¹)
    (hs : -(3/4) ≤ s) (hs' : s ≤ -(1/2))
    {D : Finset Site} (marking : Marked (clipped f) s 0 N D)
    {x : Space} (hx : x ∈ ball (0:Space) (R/4)) (hx' : Clear D x)
    {σ : ℝ} (hσ : σ ∈ Icc s 0) (hg : ∀ y ∈ ball x 1, SizeBound U σ y ≤ Y^121) :
    ‖U σ x‖ ≤ μ := by
  by_contra! hh
  have hR := f.data.hR100
  have h₂ : 2 ≤ Y := by linarith
  have hp : 0 < Y := by linarith
  have hN := h₂.trans ((grow h₂ (by decide : 1 ≤ 2000)).trans hn)
  have hA : A^4 ≤ N := (pow_le_pow_left₀ (by linarith [f.data.hA]) ha 4).trans
    ((power_grows h₂ (by decide)).trans hn)
  have hbgt := clipped_budget f (by linarith : -1 ≤ s) (by linarith) hA
  have ht : σ ∈ Icc (-1:ℝ) 0 := ⟨by linarith [hσ.1],hσ.2⟩
  have havg := high_average hy hμ f hr hx ht hg hh
  obtain ⟨hl,hl',hd,hd',_⟩ := small_scales hy
  have hsub := fits hR (ball_subset_ball (by linarith : R/4 ≤ R/2) hx) (by linarith : scale Y ≤ 1)
  obtain ⟨a,b,hab,hdiff,hi,hlen⟩ := TimeSlab.exists_oneSided_Icc
    (J := Icc (-1:ℝ) 0) (Or.inl rfl) hs hs' ⟨ht,hσ.1⟩ hd hd'
  have htime : Ioo a b ⊆ Ioo s 0 := Ioo_subset_Ioo
    (hi (left_mem_Icc.mpr hab)).2 (hi (right_mem_Icc.mpr hab)).1.2
  let B := ball x (scale Y)
  let S := Ioo a b ×ˢ B
  have hS : S ⊆ slab s (ball x 2) := prod_mono htime (ball_subset_ball (by linarith))
  have hsmall : ∀ z ∈ S, z.2 ∈ ball (0:Space) (3*R/4) := by
    intro z hz
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle z.2 x 0,mem_ball.mp (hS hz).2]
  obtain ⟨hint,hcost⟩ := unmarked_integral hrow hN hbgt marking hx' hS
  apply (mark_gap hy hw hW hn).not_ge
  refine le_trans ?_ hcost
  let F := fun z : ℝ × Space => field (clipped f) 0 z ^ 3
  have hprod : Integrable F ((volume.restrict (Ioo a b)).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod ℝ Space]
    exact hint
  change _ ≤ ∫ z in Ioo a b ×ˢ B, F z
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod F hprod]
  have heq : delay Y * floorMass Y = ∫ _ in Ioo a b, floorMass Y := by
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),hdiff]
  rw [heq]
  refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    hprod.integral_prod_left measurableSet_Ioo ?_
  intro t hmem
  have hh' := Ioo_subset_Icc_self hmem
  refine (persist hy hb hm hm' var f ha hr hsub ht havg (hi hh').1
    (by rw [abs_sub_comm]; exact hlen t hh') (le_refl 0) (by positivity)).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  change _ = excess (clipped f t) 0 z ^ 3
  rw [excess,excess,clipped_eq f t (hsmall (t,z) ⟨hmem,hz⟩)]

end Inside
end CriticalFlow
