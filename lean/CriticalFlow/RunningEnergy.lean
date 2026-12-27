-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.BallIntegrals

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

namespace Counting

/-- The maximum on the moving interval is represented on one compact
parameter set. Clamping gives a continuous extension on the whole line. -/
lemma running_max {g : ℝ → ℝ} {t : ℝ} (ht : -1 ≤ t) (hg : ContinuousOn g (Icc (-1) t)) :
    ∃ G : ℝ → ℝ, Continuous G ∧ ∀ x ∈ Icc (-1) t,
      (∀ s ∈ Icc (-1) x, g s ≤ G x) ∧ (∃ s ∈ Icc (-1) x, G x = g s) := by
  let Y := Icc (-1) t
  let c (x y : ℝ) := max (-1) (min t (min x y))
  let f (x y : ℝ) := g (c x y)
  have hc (x y : ℝ) : c x y ∈ Y :=
    ⟨le_max_left _ _,max_le ht (min_le_left _ _)⟩
  have hf : Continuous (Function.uncurry f) :=
    hg.comp_continuous (show Continuous (Function.uncurry c) by unfold c Function.uncurry; fun_prop)
      (fun z => hc z.1 z.2)
  have hY : IsCompact Y := isCompact_Icc
  refine ⟨fun x => sSup (f x '' Y),hY.continuous_sSup (f := f) hf,?_⟩
  intro x hx
  have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hi := hY.image hfx
  constructor
  · intro s hs
    have hst := hs.2.trans hx.2
    have he : f x s = g s := by
      simp [f,c,min_eq_right hs.2,min_eq_right hst,max_eq_right hs.1]
    exact le_csSup hi.bddAbove ⟨s,⟨hs.1,hst⟩,he⟩
  · obtain ⟨y,_,hy⟩ := hi.sSup_mem ((nonempty_Icc.mpr ht).image (f x))
    exact ⟨c x y,⟨le_max_left _ _,max_le hx.1
      ((min_le_right _ _).trans (min_le_left _ _))⟩,hy.symm⟩

theorem total_nn (u : Velocity) (k : Site) (s : ℝ) : 0 ≤ total u k s :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem total_initial (u : Velocity) (k : Site) :
    total u k (-1) = kinetic u k (-1) := by
  simp [total,dissipation,tube,region]

/-- This equivalent version of the running energy maximizes the sum at
one time. It controls both the instantaneous kinetic term at every earlier
time and the whole dissipation term at the final time. -/
structure Envelope (u : Velocity) (R t : ℝ) (E : ℝ → ℝ) : Prop where
  cont : Continuous E
  nn : ∀ x ∈ Icc (-1) t, 0 ≤ E x
  bound : ∀ x ∈ Icc (-1) t, ∀ k : Site, ‖point k‖ ≤ R →
    ∀ s ∈ Icc (-1) x, total u k s ≤ E x
  attains : ∀ x ∈ Icc (-1) t, ∃ k : Site, ‖point k‖ ≤ R ∧
    ∃ s ∈ Icc (-1) x, E x = total u k s

theorem exists_envelope {u : Velocity} {R t : ℝ} (hr : 0 ≤ R) (ht : -1 ≤ t)
    (hc : ∀ k, ContinuousOn (total u k) (Icc (-1) t)) :
    ∃ E, Envelope u R t E := by
  obtain ⟨F,hF,hF'⟩ := inner_sites hr
  choose g hg hg' using fun k => running_max ht (hc k)
  let E (s : ℝ) := F.sup' hF (fun k => g k s)
  have hb (x : ℝ) (hx : x ∈ Icc (-1) t) (k : Site) (hk : ‖point k‖ ≤ R)
      (s : ℝ) (hs : s ∈ Icc (-1) x) : total u k s ≤ E x :=
    ((hg' k x hx).1 s hs).trans
      (Finset.le_sup' (f := fun i => g i x) ((hF' k).mpr hk))
  refine ⟨E,Continuous.finset_sup'_apply hF (fun i _ => hg i),?_,hb,?_⟩
  · intro x hx
    exact (total_nn _ _ _).trans (hb x hx 0 (by simpa) x ⟨hx.1,le_rfl⟩)
  · intro x hx
    obtain ⟨k,hk,h⟩ := Finset.exists_mem_eq_sup' hF (fun i => g i x)
    obtain ⟨s,hs,he⟩ := (hg' k x hx).2
    exact ⟨k,(hF' k).mp hk,s,hs,h.trans he⟩

lemma Envelope.kinetic_le {u : Velocity} {R t : ℝ} {E : ℝ → ℝ}
    (he : Envelope u R t E) {x : ℝ} (hx : x ∈ Icc (-1) t)
    {k : Site} (hk : ‖point k‖ ≤ R) {s : ℝ} (hs : s ∈ Icc (-1) x) :
    kinetic u k s ≤ E x := by
  have hp : 0 ≤ dissipation u k s :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_right hp).trans (he.bound x hx k hk s hs)

lemma Envelope.dissipation_le {u : Velocity} {R t : ℝ} {E : ℝ → ℝ}
    (he : Envelope u R t E) {x : ℝ} (hx : x ∈ Icc (-1) t)
    {k : Site} (hk : ‖point k‖ ≤ R) : dissipation u k x ≤ E x :=
  (le_add_of_nonneg_left (show 0 ≤ kinetic u k x from integral_nonneg fun _ => sq_nonneg _)).trans
    (he.bound x hx k hk x ⟨hx.1,le_rfl⟩)

end Counting
end CriticalFlow
