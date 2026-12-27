-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Main
public import CriticalFlow.GlobalLog
public import CriticalFlow.WeakPower

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


/-- Global velocity and derivative bounds and both global blowup
corollaries, with the thresholds matched to the counting argument. -/
theorem whole_space (G : Regular.GlobalInputs) (S : Counting.CountInputs)
    (m : BoundedMildWellPosed) (cont : BoundedClassicalContinuation)
    (compact : LocalCompactness) (en : EnergyInequality) (bal : WeakBalance)
    (density : HelmholtzDensity) (weak : WeakCompactness) :
    GlobalBound ∧ GlobalOrlicz ∧ JointConcentration :=
  ⟨Regular.global_bound G,globalOrlicz_of_globalBound m cont (Regular.global_bound G),
    joint_of_epoch_shell (Regular.global_epoch G) (Counting.shell_theorem S)
      G.tao G.gaussian S.regularity G.extension G.cutoffs G.vorticity_law G.scaled
      compact en bal density weak⟩

end CriticalFlow
