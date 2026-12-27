-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Exponential
public import CriticalFlow.Cutoff

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- Integrability on a compact product, for use with iterated integrals. -/
theorem time_integrable {F : Pressure} {I : Set ℝ} {K : Set Space}
    (hI : IsCompact I) (hK : IsCompact K)
    (hf : ContinuousOn (Function.uncurry F) (I ×ˢ K)) :
    IntegrableOn (fun t => ∫ x in K, F t x) I volume := by
  have h : Integrable (Function.uncurry F) ((volume.restrict I).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact (hI.prod hK)
  exact h.integral_prod_left

theorem continuous_gradSq {v : Velocity} (hv : ContDiff ℝ ∞ (Function.uncurry v)) :
    Continuous (fun z : ℝ × Space => gradSq (v z.1) z.2) :=
  continuous_finsetSum _ fun i _ => (smooth_partial hv i).continuous.norm.pow 2

namespace Gaussian

def V : ℝ := 100^3 * volume.real (ball (0 : Space) 1)
def B : ℝ := 200 * V

theorem V_nonneg : 0 ≤ V := by unfold V; positivity
theorem B_nonneg : 0 ≤ B := mul_nonneg (by norm_num) V_nonneg

theorem volume_test {D : ℝ} (hd : 0 < D) :
    volume.real (closedBall (0 : Space) (100*D)) = V*D^3 := by
  rw [Measure.addHaar_real_closedBall_eq_addHaar_real_ball,Measure.real,
    Measure.addHaar_ball_of_pos volume _ (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [V,Measure.real,Space]
  ring

variable {v : Velocity} {D N T : ℝ}

theorem continuous_density (hv : ContDiff ℝ ∞ (Function.uncurry v)) (T : ℝ) :
    Continuous (Function.uncurry (gaussianDensity v T)) :=
  (((hv.continuous.norm.pow 2).const_mul T⁻¹).add (continuous_gradSq hv))

theorem uniform_bound {F : Pressure} (hf : Continuous (Function.uncurry F))
    {K : Set Space} (hk : IsCompact K) (ht : 0 < T) {M : ℝ}
    (hm : ∀ t ∈ Icc 0 T, ∀ x ∈ K, F t x ≤ M) :
    (∫ t in Icc 0 T, ∫ x in K, F t x) ≤ T * (volume.real K * M) := by
  have hi : IntegrableOn (fun t => ∫ x in K, F t x) (Icc 0 T) volume :=
    time_integrable isCompact_Icc hk hf.continuousOn
  have hc : IntegrableOn (fun _ : ℝ => volume.real K * M) (Icc 0 T) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hc' : IntegrableOn (fun _ : Space => M) K volume :=
    integrableOn_const (hs := hk.measure_lt_top.ne)
  calc
    _ ≤ ∫ _t in Icc 0 T, volume.real K * M := by
      refine setIntegral_mono_on hi hc measurableSet_Icc ?_
      intro t h
      have hft : Continuous (F t) :=
        hf.comp (show Continuous (fun x : Space => (t,x)) by fun_prop)
      rw [← smul_eq_mul,← setIntegral_const]
      exact setIntegral_mono_on (hft.continuousOn.integrableOn_compact hk)
        hc' hk.measurableSet (hm t h)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le ht.le,sub_zero]

theorem density_bound (ht : 0 < T) {t : ℝ} {x : Space}
    (h₂ : ‖v t x‖ + √(gradSq (v t) x) ≤ 10*N) :
    gaussianDensity v T t x ≤ T⁻¹*(10*N)^2 + (10*N)^2 := by
  have h₃ : ‖v t x‖^2 ≤ (10*N)^2 := pow_le_pow_left₀ (norm_nonneg _)
    ((le_add_of_nonneg_right (sqrt_nonneg _)).trans h₂) _
  have h₄ : gradSq (v t) x ≤ (10*N)^2 := by
    have hu := pow_le_pow_left₀ (sqrt_nonneg (gradSq (v t) x))
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h₂) 2
    rwa [sq_sqrt (gradSq_nonneg _ _)] at hu
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ (inv_nonneg.mpr ht.le)) h₄

theorem bulk_upper (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hD : 0 < D)
    (hN : D ≤ N) (ht : 0 < T) (ht' : T ≤ 1)
    (hh : ∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : Space) (100*D),
      ‖v t x‖ + √(gradSq (v t) x) ≤ 10*N) :
    gaussianBulk v T (100*D) ≤ B * N^5 := by
  have hN' := hD.trans_le hN
  have hbound := uniform_bound (continuous_density hv T)
    (isCompact_closedBall 0 (100*D)) ht
    (fun t h x hx => density_bound ht (hh t h x hx))
  rw [volume_test hD] at hbound
  apply hbound.trans
  calc
    _ = V * D^3 * ((1+T) * (10*N)^2) := by field_simp
    _ ≤ V * N^3 * ((1+1) * (10*N)^2) := by
      have := V_nonneg
      gcongr
    _ = _ := by unfold B; ring

theorem end_factor (hn : 0 < N) : ((N^2)⁻¹ : ℝ)^(-(3/2 : ℝ)) = N^3 := by
  rw [rpow_neg (by positivity),inv_rpow (by positivity),inv_inv,← rpow_natCast_mul hn.le,
    show (2:ℕ) * (3/2 : ℝ) = 3 by norm_num]
  norm_num

theorem terminal_upper (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hD : 0 < D) (hN : D ≤ N)
    (hh : ∀ x ∈ closedBall (0 : Space) (100*D), ‖v 0 x‖ ≤ 10*N) :
    gaussianEnd v (100*D) ((N^2)⁻¹) ≤
      N^3 * (energy (v 0) (ball 0 1) + B*N^5 * exp (-N^2/4)) := by
  let K := closedBall (0 : Space) (100*D)
  let A := ball (0 : Space) 1
  let e := fun x : Space => ‖v 0 x‖^2
  let Z := (10*N)^2 * exp (-N^2/4)
  let F := fun x : Space => ‖v 0 x‖^2 * ((N^2)⁻¹ : ℝ)^(-(3/2 : ℝ)) *
    exp (-‖x‖^2/(4*(N^2)⁻¹))
  have hn := hD.trans_le hN
  have hk : IsCompact K := isCompact_closedBall _ _
  have he : IntegrableOn e A volume :=
    ((((smooth_slice hv 0).continuous.norm.pow 2).continuousOn).integrableOn_compact
      (isCompact_closedBall (0 : Space) 1)).mono_set ball_subset_closedBall
  have hi : Integrable (A.indicator e) volume :=
    (integrable_indicator_iff (show MeasurableSet A from measurableSet_ball)).mpr he
  have hf : Continuous F := by
    have h := (smooth_slice hv 0).continuous
    unfold F
    fun_prop
  have hz : IntegrableOn (fun _ : Space => Z) K volume := integrableOn_const (hs := hk.measure_lt_top.ne)
  have hj : IntegrableOn (fun x => A.indicator e x + Z) K volume := by
    simpa only [Pi.add_def] using hi.integrableOn.add hz
  calc
    _ ≤ ∫ x in K, N^3 * (A.indicator e x + Z) := by
      refine setIntegral_mono_on (hf.continuousOn.integrableOn_compact hk)
        (hj.const_mul _) hk.measurableSet ?_
      intro x hx
      rw [end_factor hn, mul_comm (‖v 0 x‖^2), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases ha : x ∈ A
      · rw [indicator_of_mem ha]
        have hz' : 0 ≤ Z := by unfold Z; positivity
        apply le_add_of_le_of_nonneg _ hz'
        exact mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      · rw [indicator_of_notMem ha, zero_add]
        have h₁ : 1 ≤ ‖x‖ := by simpa [A,mem_ball] using ha
        have h₂ : -‖x‖^2 / (4*(N^2)⁻¹) ≤ -N^2/4 := by
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hh _ hx) _)
          (exp_le_exp.mpr h₂) (exp_pos _).le (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hi.integrableOn hz,setIntegral_const,smul_eq_mul,
        volume_test hD]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · rw [energy,← integral_indicator (show MeasurableSet A from measurableSet_ball)]
        exact setIntegral_le_integral hi (Eventually.of_forall
          (fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _))
      have := V_nonneg
      unfold Z B
      calc
        _ ≤ V * N^3 * ((10*N)^2*exp (-N^2/4)) := by gcongr
        _ = 100*V*N^5 * exp (-N^2/4) := by ring
        _ ≤ _ := by gcongr; norm_num

end Gaussian
end CriticalFlow
