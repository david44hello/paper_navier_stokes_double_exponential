-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.HeatNorm
public import CriticalFlow.Inside.SmoothData

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open LocalHeat PressureAnalysis

def Setups (T : RieszOperator) (B E D L : ℝ) : Prop :=
  ∀ {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ} {R A : ℝ},
    IsOpen Ω → IsOpen I → 2 ≤ A → 100 ≤ R → A ≤ R → closedBall 0 (2*R) ⊆ Ω →
    Icc (-1:ℝ) 0 ⊆ I → Solution U P Ω I →
    critical U (ball 0 (2*R)) (Icc (-1) 0) A →
    ∃ P₀ b V e w χ, Short.LocalRescaledSetup T B E D L A R U P P₀ b V e w χ

theorem setup (S : RieszSystem) (mean : HarmonicRadialMeanValue)
    (pr : SmoothPrimitive) {C : ℝ} (heat : HeatSemigroupTextbook C) :
    ∃ B E D L : ℝ, 0 < B ∧ 0 < E ∧ 0 < D ∧ 0 < L ∧ Setups S.op B E D L := by
  let cz := S.cz
  have h₁ := harmonicDriftConst_pos cz
  have h₂ := cz.C_CZ_pos
  obtain ⟨E,hE,H⟩ := heat_bounds heat
  obtain ⟨D,D₂,hD,_,hχ⟩ := exists_energyCutoff_constants
  obtain ⟨L,hL,en⟩ := uniform_energy
    (by positivity : 0 ≤ 9*cz.C_CZ) (by positivity : 0 ≤ 2*harmonicDriftConst cz) heat
  refine ⟨2*harmonicDriftConst cz,E,D,L,by positivity,hE,hD,hL,?_⟩
  intro U P Ω I R A ho hi ha hr ha' hb ht sol crit
  let P₀ := localRieszPressure cz R U
  let b := pressureDrift (harmonicPressure P P₀)
  let e := heatEvolution (solenoidalExtension (U (-1)) sliceCutoff R)
  have hr' : 0 < R := by linarith
  have hc := correction_setup cz mean pr ho hi (by linarith) (by linarith) hb ht sol crit
  obtain ⟨hes,he3,he6⟩ := H ha ha' hc
  have hcut := hχ R hr'
  have hsol : Solution U P (ball 0 (2*R)) (Icc (-1) 0) :=
    sol.restrict (ball_subset_closedBall.trans hb) ht
  refine ⟨P₀,b,LocalHeat.correctedVelocity U b,e,localRemainder U b sliceCutoff R,
    energyCutoff R,S.transform,ha,hr,ha',by positivity,hE,hD,hL,hsol,crit,
    (localRieszPressure_smooth cz ho hi hr' hb sol.velocity).mono (prod_mono ht Subset.rfl),
    ?_,?_,hc.b_solenoidal,hc.b_curl_free,fun _ _ => rfl,hc.harm_bound,?_,
    hes,he3,he6,fun _ _ _ _ => rfl,hcut.smooth,hcut.tsupport_subset,hcut.eq_one,
    fun y => ⟨hcut.nonneg y,hcut.le_one y⟩,?_,en R A ha ha' U P₀ b hc⟩
  · intro t hs
    exact S.identifies _ (by positivity : 0 < 2*R) (U t)
      (sol.velocity.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hz => ⟨ht hs,hb hz⟩))
  · exact pr _ _ _ isOpen_ball hi (PressureAnalysis.smooth_grad isOpen_ball hi
      (harmonicPressure_smooth cz ho hi hr' hb sol)) (-1) 0 (by norm_num) ht
  · intro t hs x hx
    have hmem := ball_subset_ball (by linarith : R ≤ 2*R) hx
    have hdu := (PressureAnalysis.smooth_slice_contDiffAt ho hi sol.velocity
      (ht (Ioo_subset_Icc_self hs)) (hb (ball_subset_closedBall hmem))).differentiableAt (by simp)
    have h := hc.corrected_eq t hs x hx
    rw [divTensor_eq_fderiv_of_divV_eq_zero hdu hdu
      (hsol.solenoidal t (Ioo_subset_Icc_self hs) x hmem)] at h
    exact h
  · intro y
    rw [div_eq_mul_inv]
    exact hcut.grad_bound y

end Inside
end CriticalFlow
