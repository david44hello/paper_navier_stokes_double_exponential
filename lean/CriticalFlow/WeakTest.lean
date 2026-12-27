-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Global
public import CriticalFlow.Inputs.Weak

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

theorem ClassicalFlow.l2_at {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) {t : ℝ} (ht : t ∈ I) : MemLp (u t) 2 volume := by
  have hc : Continuous (u t) :=
    hu.velocity.continuousOn.comp_continuous
      (show Continuous (fun x : Space => (t,x)) by fun_prop) (fun _ => ⟨ht,trivial⟩)
  obtain ⟨M,hM⟩ := hu.u_energy {t} isCompact_singleton (singleton_subset_iff.mpr ht) 0
  have h := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr
    ((hM t (mem_singleton _)).trans_lt ENNReal.coe_lt_top)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  simpa only [norm_iteratedFDerivWithin_zero,Function.uncurry_apply_pair] using h.norm.integrable_sq

theorem ClassicalFlow.smooth_at {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) {t : ℝ} (ht : t ∈ I) : ContDiff ℝ ∞ (u t) := by
  apply contDiffOn_univ.mp
  exact hu.velocity.comp (show ContDiff ℝ ∞ (fun x : Space => (t,x)) by fun_prop).contDiffOn
    (fun _ _ => ⟨ht,trivial⟩)

private theorem uniform_grad {φ : Space → Space} (hφ : solenoidalTest φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ φ x‖ ≤ C := by
  have hd := (hφ.1.fderiv_right (m := ∞) (by simp)).continuous
  have hs : IsCompact (tsupport (fderiv ℝ φ)) := hφ.2.1.fderiv ℝ
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro x
  by_cases h : x ∈ tsupport (fderiv ℝ φ)
  · exact (hC _ h).trans (le_max_right _ _)
  have hz : fderiv ℝ φ x = 0 := by
    by_contra h'
    exact h (subset_closure (show x ∈ Function.support (fderiv ℝ φ) from h'))
  rw [hz,norm_zero]
  exact le_max_left _ _

private theorem balance_le {φ : Space → Space} (hφ : solenoidalTest φ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (u : Velocity) (t : ℝ), MemLp (u t) 2 volume →
      energy (u t) univ ≤ M → ‖balance u φ t‖ ≤ L := by
  obtain ⟨C,hC,h⟩ := uniform_grad hφ
  have hs : HasCompactSupport (lap φ) := by
    rw [hasCompactSupport_iff_eventuallyEq]
    have hh (i : Fin 3) :=
      hasCompactSupport_iff_eventuallyEq.mp (compact_dx (compact_dx hφ.2.1 i) i)
    filter_upwards [eventually_all.mpr hh] with x hx
    exact Finset.sum_eq_zero (fun i _ => hx i)
  have hi : Integrable (fun x => ‖lap φ x‖^2) volume :=
    ((smooth_lap hφ.1).continuous.norm.pow 2).integrable_of_hasCompactSupport (compact_sq hs)
  refine ⟨(1+C)*M + ∫ x, ‖lap φ x‖^2, add_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro u t hu he
  have hj : Integrable (fun x => (1+C)*‖u t x‖^2) volume := hu.norm.integrable_sq.const_mul _
  have hk : Integrable (fun x => (1+C)*‖u t x‖^2 + ‖lap φ x‖^2) volume := by
    simpa only [Pi.add_def] using hj.add hi
  unfold balance
  refine (norm_integral_le_of_norm_le hk (Eventually.of_forall ?_)).trans ?_
  · intro x
    refine (norm_add_le _ _).trans ?_
    simp only [Real.norm_eq_abs]
    have h₁ := abs_real_inner_le_norm (u t x) (lap φ x)
    have h₂ := abs_real_inner_le_norm (u t x) (fderiv ℝ φ x (u t x))
    have h₃ := ((fderiv ℝ φ x).le_opNorm (u t x)).trans
      (mul_le_mul_of_nonneg_right (h x) (norm_nonneg _))
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (norm_nonneg (u t x)),
      sq_nonneg (‖u t x‖ - ‖lap φ x‖),mul_nonneg (norm_nonneg (u t x)) (norm_nonneg (lap φ x))]
  · rw [integral_add hj hi,integral_const_mul]
    rw [energy,Measure.restrict_univ] at he
    gcongr

theorem test_lipschitz (en : EnergyInequality) (bal : WeakBalance)
    {u : Velocity} {p : Pressure} {T : ℝ} (ht : 0 < T) (hu : ClassicalFlow u p (Ico 0 T))
    {φ : Space → Space} (hφ : solenoidalTest φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Ioo 0 T, ∀ t ∈ Ioo 0 T,
      dist (pairing (u t) φ) (pairing (u s) φ) ≤ L * dist t s := by
  have hM : 0 ≤ energy (u 0) univ := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨L,hL,h⟩ := balance_le hφ hM
  have h₁ (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) (ht' : t < T) :
      dist (pairing (u t) φ) (pairing (u s) φ) ≤ L * dist t s := by
    rw [dist_eq_norm,bal u p T hu φ hφ s t hs hst ht',Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    have he : ∀ᵐ r ∂volume.restrict (Icc s t), ‖balance u φ r‖ ≤ L := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hm : r ∈ Ico 0 T := ⟨hs.le.trans hr.1, hr.2.trans_lt ht'⟩
      exact h u r (hu.l2_at hm) (en u p T ht hu r hm)
    simpa only [measureReal_restrict_apply MeasurableSet.univ,univ_inter,
      volume_real_Icc_of_le hst] using norm_integral_le_of_norm_le_const he
  refine ⟨L,hL,?_⟩
  intro s hs t ht'
  rcases le_total s t with hst|hst
  · exact h₁ s t hs.1 hst ht'.2
  rw [dist_comm,dist_comm t]
  exact h₁ t s ht'.1 hst hs.2

end CriticalFlow
