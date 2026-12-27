-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Setup

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open Regular

structure Constants where
  T : RieszOperator
  B : ℝ
  E : ℝ
  D : ℝ
  L : ℝ
  bpos : 0 < B
  epos : 0 < E
  dpos : 0 < D
  lpos : 0 < L
  riesz : Short.IsDoubleRieszTransform T
  setup : Setups T B E D L

theorem make_constants (S : RieszSystem) (mean : PressureAnalysis.HarmonicRadialMeanValue)
    (pr : LocalHeat.SmoothPrimitive) {C : ℝ} (heat : LocalHeat.HeatSemigroupTextbook C) :
    Nonempty Constants := by
  obtain ⟨B,E,D,L,hb,he,hd,hl,h⟩ := setup S mean pr heat
  exact ⟨S.op,B,E,D,L,hb,he,hd,hl,S.transform,h⟩

structure Flow (c : Constants) (U : Velocity) (P : Pressure) (A R : ℝ) where
  q : Pressure
  b : Velocity
  V : Velocity
  e : Velocity
  w : Velocity
  χ : Space → ℝ
  data : Short.LocalRescaledSetup c.T c.B c.E c.D c.L A R U P q b V e w χ

def dirichlet {c U P A R} (f : Flow c U P A R) (s : ℝ) :=
  ∫ x : Space, f.χ x ^ 2 * gradSq (f.w s) x

def Vsmall (U : Velocity) (y : Space) (t r ε : ℝ) :=
  localMass U (cylinder y t r) ≤ ε*r^2

lemma window_integral {R t r l : ℝ} {y : Space}
    (ht : Icc (t-r^2) t ⊆ Icc (-1) 0) (hy : closedBall y l ⊆ ball 0 R)
    {F : ℝ × Space → ℝ} (hf : ContinuousOn F (Icc (-1) 0 ×ˢ ball 0 R)) :
    IntegrableOn F (radiusSet y t r l) ∧
    (∫ z in radiusSet y t r l, F z) =
      ∫ s in Icc (t-r^2) t, ∫ x in ball y l, F (s,x) := by
  have hi := continuous_cyl_integrable (hf.mono (prod_mono ht hy))
  refine ⟨hi,?_⟩
  unfold radiusSet boxTime
  rw [Measure.restrict_congr_set
    (show Icc (t-r^2) t =ᵐ[(volume : Measure ℝ)] Ioo (t-r^2) t from Ioo_ae_eq_Icc.symm)]
  rw [Measure.volume_eq_prod ℝ Space] at hi ⊢
  exact setIntegral_prod F hi

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

lemma Flow.drift (f : Flow c U P A R) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 0)
    {y : Space} (hy : y ∈ ball 0 R) : ‖f.b s y‖ ≤ 2*c.B*(A/R) :=
  (f.data.b_pointwise_bounds hs hy).1

lemma Flow.corr (f : Flow c U P A R) : ContinuousOn (Function.uncurry f.V)
    (Icc (-1:ℝ) 0 ×ˢ ball 0 R) :=
  f.data.V_smooth.continuousOn.mono
    (prod_mono Subset.rfl (ball_subset_ball (by linarith [f.data.hR100])))

lemma Flow.raw (f : Flow c U P A R) : ContinuousOn (Function.uncurry U)
    (Icc (-1:ℝ) 0 ×ˢ ball 0 R) :=
  f.data.sol.velocity.continuousOn.mono
    (prod_mono Subset.rfl (ball_subset_ball (by linarith [f.data.hR100])))

def modified (f : Flow c U P A R) : Pressure := fun s x => f.q s x + ‖f.b s x‖^2/2

lemma Flow.mod_cont (f : Flow c U P A R) : ContinuousOn (Function.uncurry (modified f))
    (Icc (-1:ℝ) 0 ×ˢ ball 0 R) := by
  have hs := prod_mono (Subset.refl (Icc (-1:ℝ) 0)) (ball_subset_ball (x := (0:Space))
    (by linarith [f.data.hR100] : R ≤ 2*R))
  exact (f.data.P₀_smooth.continuousOn.mono hs).add
    (((f.data.b_smooth.continuousOn.mono hs).norm.pow 2).div_const 2)

def SmallCriterion (c : Constants) (ε C : ℝ) :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, ∀ (y : Space) (t r l : ℝ), GoodWindow R y t r l →
    r*2*c.B*(A/R)*(4*Real.pi/3)^(1/6:ℝ) ≤ ε →
    Vsmall f.V y t r ε → pMass (modified f) (cylinder y t r) ≤ ε*r^2 →
      ∀ σ ∈ Ioc (t-(r/2)^2) t, ∀ x ∈ ball y (r/2), ‖U σ x‖ ≤ C/r

theorem criterion (js : JiaSverak21) (c : Constants) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ SmallCriterion c ε C := by
  obtain ⟨δ,C,hd,hC,H⟩ := js
  let ε := min (δ/3) (min ((δ/3)^3) ((δ/3)^(3/2:ℝ)))
  have hb := c.bpos
  refine ⟨ε,C+2*c.B,by unfold ε; positivity,by positivity,?_⟩
  intro U P A R f y t r l w hsmall hV hq σ hσ x hx
  obtain ⟨hr,hl,hl',ht,hy⟩ := w
  have hsub := (closedBall_subset_closedBall (by linarith : r ≤ l)).trans hy
  have e₁ := (window_integral ht hsub (f.corr.norm.pow 3)).2
  have e₂ := (window_integral ht hsub (f.mod_cont.abs.rpow_const
    (fun _ _ => Or.inr (by norm_num : (0:ℝ) ≤ 3/2)))).2
  refine (f.data.local_small_regularity hd H hr (by linarith) ht hsub
    ?_ ?_ ?_ σ hσ x hx).2
  · rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (min_le_left _ _) : ε ≤ (δ/3)^3) (sq_nonneg _))
    exact e₁.symm.trans_le hV
  · rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
      (min_le_right _ _) : ε ≤ (δ/3)^(3/2:ℝ)) (sq_nonneg _))
    exact e₂.symm.trans_le hq
  · exact (show r*(2*c.B*(A/R))*(4*Real.pi/3)^(1/6:ℝ) =
      r*2*c.B*(A/R)*(4*Real.pi/3)^(1/6:ℝ) by ring).trans_le (hsmall.trans (min_le_left _ _))

end Inside
end CriticalFlow
