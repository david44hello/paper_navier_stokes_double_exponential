-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.ChargeCover
public import CriticalFlow.ShrinkingCover
public import CriticalFlow.TailCompare

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

private theorem classical_sq {u : Velocity} {p : Pressure} {T s : ℝ}
    (hu : ClassicalFlow u p (Ico 0 T)) (hs : s ∈ Ico 0 T) :
    Integrable (fun x => ‖u s x‖^2) volume := by
  obtain ⟨B,hb⟩ := hu.u_energy {s} isCompact_singleton (singleton_subset_iff.mpr hs) 0
  have hb' := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mpr
    ((hb s (mem_singleton _)).trans_lt ENNReal.coe_lt_top)
  simpa only [norm_iteratedFDerivWithin_zero, Function.uncurry_apply_pair] using
    hb'.norm.integrable_sq

/-- Extract a finite cover at each radius from the charge bound. -/
theorem charge_cover {a : ℝ} (h : Charge a) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico 0 T) →
    ∀ r ∈ Ioo 0 (Real.sqrt T), ∃ z : Finset Space, (z.card : ℝ) ≤ C * tail u T a r ∧
      ∀ x ∈ singularSet u T, ∃ y ∈ z, dist x y < C * (1+(tail u T a r)^(5/3 : ℝ))*r := by
  obtain ⟨c,D,hc,hD,hc'⟩ := h
  let C := max c⁻¹ (D+8)
  have h₁ : c⁻¹ ≤ C := le_max_left _ _
  have h₂ : D+8 ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  intro T hT u p hu r hr
  have hpos := hr.1
  let v := u (T-r^2)
  let E := {z | a/(2*r) < ‖v z‖}
  let H := tail u T a r
  have hH : 0 ≤ H := tail_nonneg u T a hpos.le
  have hs : T - r^2 ∈ Ico 0 T := by
    constructor <;> nlinarith [Real.sq_sqrt hT.le, hr.2]
  have hi := classical_sq hu hs
  let ν := (volume.restrict E).withDensity (fun z => ENNReal.ofReal (‖v z‖^2))
  have hν (B : Set Space) (hm : MeasurableSet B) :
      ν B = ENNReal.ofReal (energy v (B ∩ E)) := by
    unfold ν energy
    rw [withDensity_apply _ hm, Measure.restrict_restrict hm]
    exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have ht : ν univ ≤ ENNReal.ofReal (r*H) := by
    rw [hν _ MeasurableSet.univ,univ_inter]
    have hh : r * H = energy v E := by
      change r * (energy v E / r) = energy v E
      field_simp
    rw [hh]
  let L := 1 + H ^ (5/3 : ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  obtain ⟨z,hz,hcover⟩ := cover_by_charged_balls (S := singularSet u T)
    hc hpos hH (show 0 ≤ D*L by unfold L; positivity) ht (by
      intro x hx
      obtain ⟨y,hy,he⟩ := hc' T hT u p hu r hr x hx
      refine ⟨y,hy,?_⟩
      rw [hν _ measurableSet_ball]
      exact ENNReal.ofReal_le_ofReal he)
  refine ⟨z,?_,?_⟩
  · calc
      _ ≤ H/c := (le_div_iff₀ hc).mpr hz
      _ = c⁻¹ * H := div_eq_inv_mul _ _
      _ ≤ C * H := by gcongr
  intro x hx
  obtain ⟨y,hy,hy'⟩ := hcover x hx
  refine ⟨y,hy,hy'.trans_le (mul_le_mul_of_nonneg_right ?_ hpos.le)⟩
  change D*L + 8 ≤ C*L
  nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ L)]

/-- Proposition 7.1 reduced to the earlier-slice charge. Both lower limits
are taken in the extended nonnegative reals. -/
theorem singular_count_of_charge {a : ℝ} (ha : 0 < a) (h : Charge a) : SingularCount a := by
  obtain ⟨C,hC,hcov⟩ := charge_cover h
  refine ⟨C,C*(6/a),hC,by positivity,?_⟩
  intro T hT u p hu
  have hc := hcov T hT u p hu
  refine ⟨hc,?_,?_⟩
  · intro F hF
    apply card_le_lower_limit hC _ _ F hF
    · filter_upwards [self_mem_nhdsWithin] with r hr using tail_nonneg u T a (le_of_lt hr)
    · filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.2 hT)] with r hr using hc r hr
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  exact mul_le_mul_right (tail_liminf_le ha hT hu) _

end CriticalFlow
