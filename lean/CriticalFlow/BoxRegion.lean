-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BoxPropagation
public import CriticalFlow.Recovery

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Propagation

def region (k : Site) (a : ℝ) : Set Space :=
  ⋃ z ∈ closure (box a), ball (shifted (point k) z) 1

def movedBox (k : Site) (a : ℝ) : Set Space := {x | x - base k ∈ box a}

theorem moved_measurable (k : Site) (a : ℝ) : MeasurableSet (movedBox k a) :=
  (Slab.box_measurable a).preimage (measurable_id.sub_const (base k))

theorem moved_energy (f : Space → Space) (k : Site) (a : ℝ) :
    energy (fun x => f (base k+x)) (box a) = energy f (movedBox k a) := by
  have h : (box a).indicator (fun x => ‖f (base k+x)‖^2) =
      (fun x => (movedBox k a).indicator (fun z => ‖f z‖^2) (base k+x)) := by
    funext x
    have he : base k + x - base k = x := by abel
    have hx : base k + x ∈ movedBox k a ↔ x ∈ box a := by
      change base k + x - base k ∈ box a ↔ _
      rw [he]
    by_cases hm : x ∈ box a
    · rw [indicator_of_mem hm,indicator_of_mem (hx.mpr hm)]
    · rw [indicator_of_notMem hm,indicator_of_notMem (mt hx.mp hm)]
  unfold energy
  rw [← integral_indicator (Slab.box_measurable _), ← integral_indicator (moved_measurable _ _),h]
  exact integral_add_left_eq_self _ _

theorem region_mem {k : Site} {a : ℝ} {x : Space} (hx : x ∈ region k a) :
    ∃ z ∈ closure (box a), dist x (shifted (point k) z) ≤ 1 := by
  obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp hx
  exact ⟨z,hz,(mem_ball.mp hx').le⟩

theorem region_buffer {k : Site} {a : ℝ} {x : Space} (hx : x ∈ movedBox k a) :
    ball x (1/2) ⊆ region k a := by
  have he : shifted (point k) (x-base k) = x := by
    unfold shifted base
    abel
  intro y hy
  refine mem_iUnion₂.mpr ⟨x-base k,subset_closure hx,?_⟩
  rw [he]
  exact ball_subset_ball (by norm_num) hy

theorem region_cutoff {k : Site} {a R C : ℝ}
    (cut : ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
      ∃ χ : Space → ℝ, Cutoff U χ C)
    (hsub : region k a ⊆ annulus 0 1 R) :
    ∃ χ : Space → ℝ, Cutoff (region k a) χ C ∧ IsCompact (tsupport χ) ∧
      (∀ x ∈ movedBox k a, χ x = 1) ∧ tsupport χ ⊆ annulus 0 1 R := by
  have hb : region k a ⊆ ball (0 : Space) R := fun _ h => (hsub h).2
  obtain ⟨χ,hχ⟩ := cut (region k a)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball) (isBounded_ball.subset hb)
  have hk := (isCompact_closedBall (0:Space) R).of_isClosed_subset (isClosed_tsupport _)
    (hχ.supp.trans (hb.trans ball_subset_closedBall))
  exact ⟨χ,hχ,hk,fun x hx => (hχ.plateau x (region_buffer hx)).eq_of_nhds,
    hχ.supp.trans hsub⟩

def unitVolume := volume.real (ball (0:Space) 1)

theorem support_volume {E : Set Space} {R : ℝ} (hr : 0 < R)
    (he : E ⊆ annulus 0 1 R) : volume.real E ≤ unitVolume * R^3 := by
  have hsub : E ⊆ ball (0:Space) R := fun _ hx => (he hx).2
  apply (measureReal_mono hsub measure_ball_lt_top.ne).trans
  rw [Measure.real,Measure.addHaar_ball_of_pos volume _ hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [unitVolume,Measure.real,Space,mul_comm]

end Propagation
end CriticalFlow
