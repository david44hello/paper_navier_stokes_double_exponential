-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Assembly
public import CriticalFlow.Inside.Concentration
public import CriticalFlow.LocalLog

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open Regular

/-- The exceptional cubes, smooth regions and vorticity intervals on
an interior ball. The polynomial bounds are independent of its radius. -/
theorem local_epoch (G : LocalInputs) : LocalEpoch := by
  obtain ⟨C,hC⟩ := G.heat
  obtain ⟨B,E,D,L,hb,he,hd,hl,H⟩ := setup G.riesz G.mean G.primitive hC
  let c : Constants := ⟨G.riesz.op,B,E,D,L,hb,he,hd,hl,G.riesz.transform,H⟩
  have int := Interior.interior_estimate G.interior
  obtain ⟨Y,F,hy,hf,h⟩ := after_slice c G.js G.kernel G.interpolation int
  obtain ⟨K,m⟩ := G.averaging
  obtain ⟨M,hm,var⟩ := variation c G.calculus m
  obtain ⟨Z,T⟩ := G.potential
  exact ⟨1,one_pos,fun _ hμ _ => construct hμ hy hf hm int m var T h⟩

/-- Theorem 6.1. -/
theorem interior_bound (G : LocalInputs) : LocalBound :=
  local_bound (local_epoch G) G.tao G.gaussian G.extension G.cutoffs G.vorticity_law

/-- Corollary 6.2. Local suitability and pressure integrability through
the upper time are retained in LocalOrlicz. -/
theorem interior_blowup (G : LocalInputs) (cz : OrliczLocal.CalderonZygmundRiesz)
    (harm : OrliczLocal.HarmonicInteriorEstimate) : LocalOrlicz :=
  OrliczLocal.localOrlicz_of_localBound_riesz G.js cz harm (interior_bound G)

end Inside
end CriticalFlow
