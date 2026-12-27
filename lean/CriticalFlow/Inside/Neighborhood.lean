-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Dirichlet

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

/-- The test scale can be chosen before decreasing the marking threshold. -/
lemma neighborhood_scales {X Y W N : ℝ}
    (hx : 64 ≤ X) (hy : Y = X^300) (hw : 0 < W) (hW : 625*W*8 ≤ Y)
    (hn : Y^85 ≤ N) :
    let r := (Y^40)⁻¹
    let l := Y^10*r
    Scales Y r l ∧ r^2 ≤ duration X/4 ∧ earlySize X ≤ Y ∧
    hitCost W N ≤ r^2/Y^4 := by
  intro r l
  have h₂ : 2 ≤ X := by linarith
  have hpos : 0 < X := by linarith
  have hxy : X ≤ Y := by rw [hy]; exact grow h₂ (by decide)
  have hp : 0 < Y := by linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  refine ⟨⟨by linarith,by unfold r; positivity,le_rfl,rfl⟩,?_,?_,?_⟩
  · have h : X^80 ≤ Y := by rw [hy]; exact power_grows h₂ (by decide)
    have h₃ : 4*X^80 ≤ Y^80 := by
      calc
        _ ≤ Y*Y := mul_le_mul (by linarith) h (by positivity) hp.le
        _ = Y^2 := (sq Y).symm
        _ ≤ _ := power_grows (by linarith) (by decide)
    unfold r duration
    rw [inv_pow,← pow_mul]
    field_simp
    norm_num
    linarith only [h₃]
  · unfold earlySize
    rw [hy]
    exact power_grows h₂ (by decide)
  · unfold hitCost r
    calc
      _ = 625*W*8/N := by ring
      _ ≤ Y/Y^85 := (div_le_div_of_nonneg_right hW hN.le).trans
        (div_le_div_of_nonneg_left hp.le (by positivity) hn)
      _ = _ := by field_simp

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

lemma clip_mass_eq (f : Flow c U P A R)
    {S : Set (ℝ × Space)} (hm : MeasurableSet S)
    (hs : ∀ z ∈ S, z.2 ∈ ball (0:Space) (3*R/4)) :
    localMass U S = ∫ z in S, field (clipped f) 0 z^3 := by
  refine setIntegral_congr_fun hm fun z hz => ?_
  simp [field,excess,clipped_eq f _ (hs z hz)]

theorem preliminary {X t s Y N W C : ℝ}
    (f : Flow c U P A R) (hf : First f X t s)
    (hx : 64 ≤ X) (hy : Y = X^300) (ha : A ≤ X) (hr : 2*c.B*A ≤ R)
    (hvol : ballVolume ≤ Y) (hw : 0 < W) (hW : 625*W*8 ≤ Y) (hrow : Counting.RowBound W)
    (hn : Y^85 ≤ N)
    (check : Checked c C Y) {D : Finset Site} (hmark : Marked (clipped f) s 0 N D)
    {x : Space} (hball : x ∈ ball (0:Space) (R/4)) (hx' : Clear D x)
    {σ : ℝ} (hσ : σ ∈ Icc s 0) {y : Space} (hy' : y ∈ ball x 1) :
    let r := (Y^40)⁻¹
    ∀ τ ∈ Ioc (σ-(r/2)^2) σ, ∀ z ∈ ball y (r/2), ‖U τ z‖ ≤ C/r := by
  intro r
  let l := Y^10*r
  obtain ⟨sc,hlen,hsize,hcost⟩ := neighborhood_scales hx hy hw hW hn
  have hY : X ≤ Y := by rw [hy]; exact grow (by linarith) (by decide)
  have hy₀ : 2 ≤ Y := by linarith
  have hn' := (grow hy₀ (by decide : 1 ≤ 85)).trans hn
  have hN : A^4 ≤ N := by
    have hA := f.data.hA
    exact (pow_le_pow_left₀ (by linarith) (ha.trans hY) 4).trans
      ((power_grows hy₀ (by decide)).trans hn)
  have hs : -1 ≤ s := by linarith [hf.start]
  have hs' : s ≤ 0 := by linarith [hf.stop]
  have hbgt := clipped_budget f hs hs' hN
  have hR := f.data.hR100
  have hl : l ≤ 1 := sc.le_one
  have hsub : closedBall y l ⊆ ball (0:Space) (R/2) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball] at hy' hball ⊢
    linarith [dist_triangle z y x,dist_triangle z x 0]
  have ht : Icc (σ-r^2) σ ⊆ Icc (-1:ℝ) 0 :=
    Icc_subset_Icc (by linarith [hσ.1,hf.start,(duration_bounds hx).2]) hσ.2
  have hsub' : closedBall y l ⊆ ball (0:Space) R :=
    hsub.trans (ball_subset_ball (by linarith))
  refine check f (ha.trans hY) hr y σ r l sc ⟨sc.pos,sc.order,hl,ht,hsub'⟩ (Or.inl ?_)
  let Q := radiusSet y σ r l
  have hm : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  rcases le_or_gt s (σ-r^2) with he|he
  · have hQ : Q ⊆ slab s (ball x 2) := by
      intro z hz
      refine ⟨⟨he.trans_lt hz.1.1,hz.1.2.trans_le hσ.2⟩,?_⟩
      rw [mem_ball] at hy' ⊢
      linarith [mem_ball.mp hz.2,dist_triangle z.2 y x]
    rw [clip_mass_eq f hm (fun _ hz => ball_subset_ball (by linarith : R/2 ≤ 3*R/4)
      (hsub (ball_subset_closedBall hz.2)))]
    exact (unmarked_integral hrow (hy₀.trans hn') hbgt hmark hx' hQ).2.trans hcost
  · have hi := (window_integral ht hsub' (f.raw.norm.pow 3)).1
    calc
      _ ≤ ∫ _z in Q, Y^3 := by
        refine setIntegral_mono_on hi (integrableOn_const (cylinder_finite _ _ _ _)) hm ?_
        intro z hz
        have htime : z.1 ∈ Icc (s-duration X/4) (s+duration X/4) :=
          ⟨by linarith [hz.1.1,hσ.1],by linarith [hz.1.2]⟩
        have h := (hf.early z.1 htime z.2 (hsub (ball_subset_closedBall hz.2))).trans hsize
        apply pow_le_pow_left₀ (norm_nonneg _) _ 3
        change ‖U z.1 z.2‖ ≤ Y
        unfold SizeBound jet at h
        linarith [sqrt_nonneg (gradSq (U z.1) z.2),norm_nonneg (iteratedFDeriv ℝ 2 (U z.1) z.2)]
      _ ≤ _ := by
        unfold Q radiusSet
        rw [setIntegral_const,smul_eq_mul,cylinder_volume σ y sc.lp]
        have hpos : 0 < Y := by linarith
        have hl₁ : l = (Y^30)⁻¹ := by unfold l r; field_simp
        calc
          _ ≤ r^2*(l^3*Y)*Y^3 := by gcongr
          _ = r^2/Y^86 := by rw [hl₁]; field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (power_grows hy₀ (by decide))

end Inside
end CriticalFlow
