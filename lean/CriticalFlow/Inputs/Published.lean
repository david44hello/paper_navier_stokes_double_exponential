-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! # Specialized published inputs

These are propositions, restricted to smooth fields. They have no proof
constant in this file. The derivatives at time endpoints in the weighted
inequalities are evaluated using smooth extensions.
-/

end CriticalFlow
