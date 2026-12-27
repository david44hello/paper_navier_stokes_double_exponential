-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Weak L³ distribution control gives a quadratic tail with a universal constant. -/
theorem weak_tail_bound {X : Type} [MeasurableSpace X] (ν : Measure X)
    {f : X → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hweak : ∀ t : ℝ, 0 < t → ν {x | t < f x} ≤ ENNReal.ofReal (M / t^3)) :
    (∫⁻ x in {x | a < f x}, ENNReal.ofReal (f x ^ 2) ∂ν) ≤ ENNReal.ofReal (3 * M / a) := by
  let E := {x | a < f x}
  let μ := ν.restrict E
  let g : ℝ → ℝ≥0∞ := fun t => μ {x | t < f x} * ENNReal.ofReal t
  have h₀ : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) =
      ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ), g t := by
    have hh := lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (f := f) (Eventually.of_forall hf0) hf.aemeasurable (by norm_num : (0 : ℝ) < 2)
    norm_num [g] at hh ⊢
    exact hh
  have low : (∫⁻ t in Ioc (0 : ℝ) a, g t) ≤
      ENNReal.ofReal (M / a^3 * (a^2/2)) := by
    have hμ : μ univ ≤ ENNReal.ofReal (M / a^3) := by
      simpa [μ,E] using hweak a ha
    have ht : IntegrableOn (fun s : ℝ => s) (Ioc 0 a) volume :=
      (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    calc
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (M/a^3) * ENNReal.ofReal t := by
        exact lintegral_mono (fun t => mul_le_mul_left ((measure_mono (subset_univ _)).trans hμ) _)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal ht (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hx.1.le),
          ← intervalIntegral.integral_of_le ha.le, integral_id, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  have high : (∫⁻ t in Ioi a, g t) ≤ ENNReal.ofReal (M * a⁻¹) := by
    have ht := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha
    calc
      _ ≤ ∫⁻ t in Ioi a, ENNReal.ofReal M * ENNReal.ofReal (t^(-2 : ℝ)) := by
        refine setLIntegral_mono' measurableSet_Ioi ?_
        intro t ht'
        have hp : 0 < t := lt_trans ha ht'
        have hb : μ {x | t < f x} ≤ ENNReal.ofReal (M/t^3) :=
          le_trans (Measure.restrict_le_self _) (hweak t hp)
        apply le_trans (mul_le_mul_left hb (ENNReal.ofReal t))
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM,
            Real.rpow_neg hp.le, Real.rpow_two]
        exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal ht (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact Real.rpow_nonneg (ha.trans hx).le _),
          integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha,
          ← ENNReal.ofReal_mul hM]
        norm_num [Real.rpow_neg_one]
  have hd : Disjoint (Ioc 0 a) (Ioi a) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [h₀, ← Ioc_union_Ioi_eq_Ioi ha.le, lintegral_union measurableSet_Ioi hd]
  apply le_trans (mul_le_mul_right (add_le_add low high) _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp; ring))

end CriticalFlow
