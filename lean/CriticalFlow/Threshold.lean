-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.ScaledCriterion
public import CriticalFlow.Bootstrap
public import CriticalFlow.Exterior

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

def normalizedTest (u : Velocity) (p : Pressure) (s : ℝ) (h : ℝ → ℝ) :=
  cylNorm (rescale u 0 s (1/2)) 3 +
    cylNorm (rescalePressure (fun t x => p t x - h t) 0 s (1/2)) (3/2)

def rate (C E : ℝ) := C * (√E + E)

theorem choose_small {C ε : ℝ} (hC : 1 ≤ C) (he : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      4*C*exp (2*C)*γ < (8*C^2)⁻¹ ∧ rate C (4*C*exp (2*C)*γ + γ) ≤ ε := by
  let f := fun γ => rate C (4*C*exp (2*C)*γ + γ)
  let g := fun γ => 4*C*exp (2*C)*γ
  have hc : 0 < C := by linarith
  have hf : Continuous f := by unfold f rate; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have he' : f 0 < ε := by simpa [f,rate] using he
  have hg' : g 0 < (8*C^2)⁻¹ := by simp [g]; positivity
  have hv := (hf.continuousAt.eventually (gt_mem_nhds he')).and
    (hg.continuousAt.eventually (gt_mem_nhds hg'))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨r/2,by positivity,?_⟩
  intro γ hγ hγ'
  have hm := h (y := γ) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hγ]; linarith)
  exact ⟨hm.2,hm.1.le⟩

/-- At a singular point the bounds from the localized energy inequality
cannot all hold with small data on the interval to the earlier top.
The threshold depends only on the constants in the two estimates. -/
theorem earlier_obstruction (js : JiaSverak21) {C : ℝ} (hc : 1 ≤ C) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico (-1) 0) → singular u univ (Ico (-1) 0) 0 0 →
      ∃ t ∈ Ioo (-1/2 : ℝ) 0, ∀ (E h : ℝ → ℝ) (γ : ℝ),
        ContDiffOn ℝ ∞ h (Ioo (-1) 0) → 0 ≤ γ → γ ≤ γ₀ → Continuous E →
        (∀ x ∈ Icc (-1) t, 0 ≤ E x) → E (-1) ≤ C*γ →
        (∀ x ∈ Icc (-1) t, E x ≤ C * (γ + (∫ y in (-1 : ℝ)..x, E y) +
          (E x + γ)^(3/2 : ℝ))) →
        rate C (E t + γ) < normalizedTest u p t h := by
  obtain ⟨ε,he,H⟩ := singular_lower_test js
  obtain ⟨γ₀,hγ₀,hsmall⟩ := choose_small hc he
  refine ⟨γ₀,hγ₀,?_⟩
  intro u p hu hs
  obtain ⟨t,ht,hfail⟩ := H u p hu hs
  refine ⟨t,ht,?_⟩
  intro E h γ hh hg hg' hcont hpos hinit hstep
  obtain ⟨hl,hr⟩ := hsmall γ hg hg'
  have hc' : 0 < C := by linarith
  have hb := energy_bootstrap hc hg (by linarith [ht.1] : -1 ≤ t) ht.2.le hcont hpos
    hinit (le_of_eq (mul_inv_cancel₀ (by positivity : 8*C^2 ≠ 0))) hl hstep
  refine lt_of_le_of_lt (le_trans ?_ hr) (hfail h hh)
  unfold rate
  gcongr

end Counting
end CriticalFlow
