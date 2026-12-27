-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Averages

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open Regular PressureAnalysis

def Variation (c : Constants) (M : ℝ) :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, ∀ {y : Space} {l : ℝ},
    0 < l → closedBall y l ⊆ ball (0:Space) R →
    ∀ s ∈ Icc (-1:ℝ) 0, ∀ t ∈ Icc (-1:ℝ) 0,
      ‖spatialAverage (f.V s) y l - spatialAverage (f.V t) y l‖ ≤
        M*A^2/l^3*|s-t|

lemma variation_sum {A B D C l v u p : ℝ}
    (ha : 2 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (hc : 0 < C) (hl : 0 < l)
    (hv : v ≤ C/l^3 * (B*A^3)^(1/3:ℝ))
    (hu : u ≤ C/l^3 * (A^3)^(2/3:ℝ))
    (hp : p ≤ C/l^3 * (D*A^3)^(2/3:ℝ)) :
    v + u + p ≤ C*(B^(1/3:ℝ)+1+D^(2/3:ℝ))*A^2/l^3 := by
  have ha' : 0 < A := by linarith
  have h₁ : (A^3)^(1/3:ℝ) = A := by
    rw [← rpow_natCast A 3,← rpow_mul ha'.le]; norm_num
  have h₂ : (A^3)^(2/3:ℝ) = A^2 := by
    rw [← rpow_natCast A 3,← rpow_mul ha'.le]; norm_num
  rw [mul_rpow hb (by positivity),h₁] at hv
  rw [h₂] at hu
  rw [mul_rpow hd (by positivity),h₂] at hp
  have h : v ≤ C/l^3*(B^(1/3:ℝ)*A^2) := hv.trans (by gcongr; nlinarith)
  exact (add_le_add (add_le_add h hu) hp).trans_eq (by ring)

/-- The corrected equation yields (6.6), uniformly up to the terminal time.
The original pressure never appears on the right hand side. -/
theorem variation (c : Constants) (cal : AverageCalculus)
    {C : ℝ} (m : MollifierBounds C) : ∃ M, 0 < M ∧ Variation c M := by
  obtain ⟨K,hK⟩ := c.riesz.cz_bound
  let B := 4 + 32 * (4 * Real.pi / 3) * c.B ^ 3
  let D := (9 * (K : ℝ) + 1) ^ (3 / 2 : ℝ)
  have hb := c.bpos
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hc := m.pos
  let M := C*(B^(1/3:ℝ)+1+D^(2/3:ℝ))
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,?_⟩
  intro U P A R f y l hl hball s hs t ht
  let J := Icc (-1:ℝ) 0
  let F := fun σ => spatialAverage (f.V σ) y l
  have hJ : TimeSlab J := Or.inl rfl
  have hsub : ball (0:Space) R ⊆ ball 0 (2*R) :=
    ball_subset_ball (by linarith [f.data.hR100])
  have hv : smooth f.V (ball 0 R) J := f.data.V_smooth.mono (prod_mono Subset.rfl hsub)
  have hcont : ContinuousOn F J := cal.continuous hl hball hv
  refine hJ.lipschitz_of_interior_deriv_le (s := -1) (A := F)
    (show 0 ≤ M*A^2/l^3 by positivity) (hcont.mono inter_subset_left) ?_
      s ⟨hs,hs.1⟩ t ⟨ht,ht.1⟩
  intro σ hσ
  have hi := Ioo_subset_Icc_self hσ
  have hu := Short.smooth_slice_contDiffOn f.data.sol.velocity hi
  obtain ⟨hlap,h₁⟩ := m.second hl hball _ (Short.smooth_slice_contDiffOn f.data.V_smooth hi)
  obtain ⟨hdiv,h₂⟩ := m.product hl hball _ hu
  obtain ⟨hgrad,h₃⟩ := m.first hl hball _ (Short.smooth_slice_contDiffOn f.data.P₀_smooth hi)
  have htst := cal.test hl hball isOpen_ball hv hσ _ _ _ hlap hdiv hgrad (by
    intro x hx
    have hdu := (hu.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)
    rw [divOuter_eq_fderiv hdu hdu (f.data.sol.solenoidal σ hi x (hsub hx))]
    have heq := f.data.corrected_eq σ hσ x hx
    exact sub_eq_iff_eq_add.mp heq |>.trans (by abel))
  refine ⟨htst.differentiableAt,?_⟩
  rw [htst.deriv]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  have hU : cubeMass (U σ) (ball 0 R) ≤ A^3 :=
    (setIntegral_mono_set (f.data.crit σ hi).1
      (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)).trans
        (f.data.crit σ hi).2
  refine variation_sum f.data.hA hB hD hc hl (h₁.trans ?_) (h₂.trans ?_) (h₃.trans ?_)
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ => by positivity)
      (f.data.V_cubeMass_ball_R hi).2 (by norm_num)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ => by positivity)
      hU (by norm_num)) (by positivity)
  · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ => by positivity)
      (f.data.P₀_L32_ball_R hK hi) (by norm_num)) (by positivity)

end Inside
end CriticalFlow
