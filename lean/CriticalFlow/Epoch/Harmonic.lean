-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.EpochSmooth
public import CriticalFlow.Pressure.Correction
public import CriticalFlow.CellPartition

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Regular

open Real

def excess (u : Space → Space) (b : ℝ) (y : Space) := max (‖u y‖-b) 0

def excessNorm (u : Space → Space) (b : ℝ) (S : Set Space) :=
  lpNorm (excess u b) 3 (volume.restrict S)

def spin (u : Space → Space) (k : Site) (R : ℝ) :=
  √(energy (curl u) (ball (point k) R))

theorem mean_sub {u v : Space → Space} {k : Site} {R : ℝ} (hr : 0 < R)
    (hu : IntegrableOn u (ball (point k) R)) (hv : IntegrableOn v (ball (point k) R)) :
    meanSize (u-v) k R ≤ meanSize u k R + meanSize v k R := by
  unfold meanSize
  rw [← mul_add,← integral_add hu.norm hv.norm]
  exact mul_le_mul_of_nonneg_left (integral_mono (hu.sub hv).norm (hu.norm.add hv.norm)
    (fun _ => norm_sub_le _ _)) (by positivity)

theorem mean_nn (u : Space → Space) (k : Site) {R : ℝ} (hr : 0 < R) :
    0 ≤ meanSize u k R :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)

/-- Recover a harmonic remainder by solving for the curl restricted to
one ball. This uses no control of the velocity outside that ball. -/
theorem harmonic_remainder {C : ℝ} (T : PotentialFacts C)
    {k : Site} {R : ℝ} (hr : 4 ≤ R) {u : Space → Space}
    (hu : ContDiffOn ℝ ∞ u (ball (point k) R))
    (hi : IntegrableOn u (ball (point k) R))
    (hw : IntegrableOn (fun y => ‖curl u y‖^2) (ball (point k) R))
    (hd : ∀ y ∈ ball (point k) R, divV u y = 0) :
    ∃ V : Space → Space, MemLp V 6 volume ∧ lpNorm V 6 volume ≤ C * spin u k R ∧
      ∀ y ∈ ball (point k) 2,
        ‖u y - V y‖ ≤ C*meanSize u k R + C^3 * spin u k R := by
  have hr' : 0 < R := by linarith
  have hc := zero_le_one.trans T.one
  obtain ⟨hf,hlap⟩ := T.vector _ _ u hu hd
  obtain ⟨V,hv,hl,h₆,hb⟩ := T.potential _ _ hr' _ hf hw
  have hzero : ∀ y ∈ ball (point k) R, lap (u-V) y = 0 := by
    intro y hy
    have hu' := hu.contDiffAt (isOpen_ball.mem_nhds hy)
    have hv' := hv.contDiffAt (isOpen_ball.mem_nhds hy)
    exact (PressureAnalysis.lap_sub (hu'.of_le (by simp)) (hv'.of_le (by simp))).trans
      (by rw [hlap y hy,hl y hy,sub_self])
  have hvint : IntegrableOn V (ball (point k) R) := by
    have : IsFiniteMeasure (volume.restrict (ball (point k) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (h₆.restrict _).integrable (by norm_num)
  refine ⟨V,h₆,hb,?_⟩
  intro y hy
  have h := T.harmonic k R (u-V) hr' (hu.sub hv) (hi.sub hvint) hzero y
    (ball_subset_ball (by linarith : (2:ℝ) ≤ R/2) hy)
  have hb' : meanSize V k R ≤ C * (C * spin u k R) :=
    (T.six k R V (by linarith) h₆).trans (mul_le_mul_of_nonneg_left hb hc)
  exact h.trans ((mul_le_mul_of_nonneg_left
    ((mean_sub hr' hi hvint).trans (add_le_add le_rfl hb')) hc).trans_eq (by ring))

/-- A spatially constant part smaller than b is discarded before
estimating the L³ norm. This avoids any loss proportional to b. -/
theorem excess_spin {C : ℝ} (T : PotentialFacts C)
    {k : Site} {R b : ℝ} (hr : 4 ≤ R) {u : Space → Space}
    (hu : ContDiffOn ℝ ∞ u (ball (point k) R))
    (hi : IntegrableOn u (ball (point k) R))
    (hw : IntegrableOn (fun y => ‖curl u y‖^2) (ball (point k) R))
    (hd : ∀ y ∈ ball (point k) R, divV u y = 0)
    {S : Set Space} (hm : MeasurableSet S) (hs : S ⊆ ball (point k) 2)
    (hb : C*meanSize u k R ≤ b) :
    excessNorm u b S ≤ (C*(C+C^3)) * spin u k R := by
  obtain ⟨V,h₆,hv,hrem⟩ := harmonic_remainder T hr hu hi hw hd
  have hc := zero_le_one.trans T.one
  have hn : 0 ≤ spin u k R := sqrt_nonneg _
  have hd' : 0 ≤ C^3 * spin u k R := by positivity
  have hu' := hu.continuousOn.mono (hs.trans (ball_subset_ball (by linarith : 2 ≤ R)))
  have hcont : ContinuousOn (excess u b) S :=
    by unfold excess; fun_prop
  have hle (y) (hy : y ∈ S) : |excess u b y| ≤ ‖V y‖ + C^3 * spin u k R := by
    unfold excess
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (add_nonneg (norm_nonneg _) hd')
    linarith [hrem y (hs hy),norm_sub_norm_le (u y) (V y)]
  exact (T.holder _ _ hm hs _ V _ hd' h₆ hcont hle).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) hc).trans_eq (by ring))

end Regular
end CriticalFlow
