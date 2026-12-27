-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Logarithmic
public import CriticalFlow.ShellCharge

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Propagation

theorem tail_antitone {u : Velocity} {p : Pressure} {I : Set ℝ}
    (hu : ClassicalFlow u p I) {s : ℝ} (hs : s ∈ I) {a a' : ℝ} (ha : a' ≤ a) :
    tailEnergy (u s) a ≤ tailEnergy (u s) a' :=
  setIntegral_mono_set (hu.l2_at hs).norm.integrable_sq.integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ hx => lt_of_le_of_lt ha hx)

/-- Proposition 4.1, Corollaries 4.2 and 5.3, and Proposition 7.1 can
use the same threshold. The two internal analytic premises are explicit. -/
theorem joint_at_small_thresholds
    (epochs : EpochTheorem) (shell : Counting.ShellEnergy)
    (tao : Tao41) (tao' : Tao43) (js : JiaSverak21) (ext : SmoothExtension)
    (cut : SmoothCutoffs) (law : VorticityEquation) (sc : ClassicalScaling)
    (compact : LocalCompactness) (en : EnergyInequality) (bal : WeakBalance)
    (density : HelmholtzDensity) (weak : WeakCompactness) :
    ∃ m : ℝ, 0 < m ∧ ∀ μ : ℝ, 0 < μ → μ ≤ m →
      ∃ a : ℝ, 0 < a ∧ AnnularConcentration a μ ∧
        Persistence a ∧ DensityBound a ∧ SingularCount a := by
  obtain ⟨m,hm₀,_,family⟩ := annular_family epochs tao tao' ext cut law
  refine ⟨m,hm₀,?_⟩
  intro μ hμ hμ'
  obtain ⟨a,C,ha,hC,h₁,h₂⟩ := family μ hμ hμ'
  obtain ⟨b,hb,h₃⟩ := counting_of_shell js sc shell
  have hm := lt_min ha hb
  have hp : BeforeTrace (min a b) C := by
    intro M hM u p hu ht
    have hlt := tail_antitone hu (show (-1:ℝ) ∈ Ico (-1:ℝ) 0 by norm_num)
      (min_le_left a b)
    exact h₂ M hM u p hu (hlt.trans ht)
  have hp' := persistence_of_before compact en bal density weak sc hm hC hp
  refine ⟨min a b,hm,?_,hp',density_of_persistence hp',h₃ _ hm (min_le_right _ _)⟩
  obtain ⟨D,hD,H⟩ := h₁
  refine ⟨D,hD,?_⟩
  intro M hM u p hu ht
  have hlt := tail_antitone hu (show (-1:ℝ) ∈ Icc (-1:ℝ) 0 by norm_num)
    (min_le_left a b)
  exact H M hM u p hu (hlt.trans ht)

theorem joint_of_epoch_shell
    (epochs : EpochTheorem) (shell : Counting.ShellEnergy)
    (tao : Tao41) (tao' : Tao43) (js : JiaSverak21) (ext : SmoothExtension)
    (cut : SmoothCutoffs) (law : VorticityEquation) (sc : ClassicalScaling)
    (compact : LocalCompactness) (en : EnergyInequality) (bal : WeakBalance)
    (density : HelmholtzDensity) (weak : WeakCompactness) :
    JointConcentration := by
  obtain ⟨m,hm,H⟩ := joint_at_small_thresholds epochs shell tao tao' js ext cut law sc
    compact en bal density weak
  obtain ⟨a,ha,h⟩ := H m hm le_rfl
  exact ⟨a,m,ha,hm,h⟩

end CriticalFlow
