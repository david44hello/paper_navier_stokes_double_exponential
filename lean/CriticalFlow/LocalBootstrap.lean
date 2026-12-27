-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.BallPair

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


open Real

namespace Counting

private theorem combine_cost {A B C γ J Y : ℝ} (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hg : 0 ≤ γ) (hj : 0 ≤ J) (hy : 0 ≤ Y) :
    A*γ + B*J + C*Y ≤ (A+B+C)*(γ+J+Y) := by
  rw [add_mul (A+B),add_mul A]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (by linarith) ha)
    (mul_le_mul_of_nonneg_left (by linarith) hb))
    (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- Take the cutoff inequality at a maximizing site and an intermediate
time. The right hand side uses the same final time in every term. -/
theorem energy_step (cal : CompactCylinderCalculus)
    (en : CutoffEnergyInequality) {D : ℝ} (hd : 1 ≤ D) (hD : HolderOnBalls D)
    {W C K : ℝ} (hw : 0 < W) (hc : 1 ≤ C) (hk : 0 < K) (pair : Pairs W C K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {u p g E a ε R t}, ShellData u p g E a ε R t W C →
      ∀ x ∈ Icc (-1) t, E x ≤ M * ((ε+a^2) + (∫ s in (-1:ℝ)..x, E s) +
        (E x + (ε+a^2))^(3/2:ℝ)) := by
  obtain ⟨L,hL,H⟩ := en
  have hv := volumeTwo_nn
  have hl : 0 < L := by linarith
  have hc' := zero_le_one.trans hc
  have hd' := zero_le_one.trans hd
  let A := 1+volumeTwo+256*W*(D*C)
  let B := 256*W
  let F := 2*K^(3/2:ℝ)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨L*(A+B+F),by positivity,?_⟩
  intro u p g E a ε R t d x hx
  obtain ⟨k,hk',s,hs,hmax⟩ := d.env.attains x hx
  obtain ⟨hub,h,hh,hi,hpb⟩ := pair d x hx k hk'
  have hu := local_integrable d.flow.velocity (d.active hx) (by norm_num : (0:ℝ) ≤ 3) k 2
  have hflux := flux_cost hD hu hi hub hpb
  have hkin := d.kinetic_double hd hD cal hx hk'
  have hi₀ := initial_local d.flow d.ep.le (d.low k hk')
  let γ := ε+a^2
  let J := ∫ s in (-1:ℝ)..x, E s
  have hg : 0 ≤ γ := add_nonneg d.ep.le (sq_nonneg a)
  have hj : 0 ≤ J := d.primitive_nn hx
  have hz : 0 ≤ E x + (ε+a^2) := add_nonneg (d.env.nn x hx) hg
  rw [mul_rpow hk.le hz] at hflux
  refine (hmax.le.trans (H u p d.flow.toSolution k x (d.active hx) h hh hi s hs)).trans ?_
  rw [mul_assoc L]
  apply mul_le_mul_of_nonneg_left _ hl.le
  refine le_trans ?_ (combine_cost hA.le hB.le hF.le hg hj (rpow_nonneg hz (3/2:ℝ)))
  unfold A B F
  linarith only [hflux,hkin,hi₀]

theorem initial_step {u p g E a ε R t W C} (d : ShellData u p g E a ε R t W C) :
    E (-1) ≤ (1+volumeTwo)*(ε+a^2) := by
  have ht : -1 ≤ t := by linarith [d.time.1]
  obtain ⟨k,hk,s,hs,he⟩ := d.env.attains (-1) ⟨le_rfl,ht⟩
  have hs' : s = -1 := le_antisymm hs.2 hs.1
  rw [he,hs',total_initial]
  have hfc := d.flow.continuous_slice (show (-1:ℝ) ∈ Ico (-1:ℝ) 0 by simp)
  have hi : IntegrableOn (fun y => ‖u (-1) y‖^2) (ball (point k) 2) :=
    ((hfc.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (point k) 2)).mono_set ball_subset_closedBall
  exact (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall (ball_subset_ball (by norm_num : (1:ℝ) ≤ 2)))).trans
      (initial_local d.flow d.ep.le (d.low k hk))

theorem local_bootstrap (cal : CompactCylinderCalculus) (en : CutoffEnergyInequality)
    (half : HalfScaleNorms) (pr : PressureRow)
    {D : ℝ} (hd : 1 ≤ D) (hD : HolderOnBalls D)
    {W C : ℝ} (hw : 0 < W) (hc : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {u p g E a ε R t}, ShellData u p g E a ε R t W C →
      SmallEnergyData u p t L (ε+a^2) := by
  obtain ⟨K,hk,pair⟩ := paired_estimates pr hw hc
  obtain ⟨M,hm,H⟩ := energy_step cal en hd hD hw hc hk pair
  obtain ⟨N,hn,H'⟩ := test_estimate half hk pair
  have hv := volumeTwo_nn
  let L := 1+volumeTwo+M+N
  have hl : 1 ≤ L := by unfold L; linarith
  refine ⟨L,hl,?_⟩
  intro u p g E a ε R t d
  obtain ⟨h,hh,hb⟩ := H' d
  have hg : 0 ≤ ε+a^2 := add_nonneg d.ep.le (sq_nonneg a)
  refine ⟨E,h,hh,d.env.cont,d.env.nn,(initial_step d).trans
    (mul_le_mul_of_nonneg_right (by unfold L; linarith) hg),?_,hb.trans ?_⟩
  · intro x hx
    have hj := d.primitive_nn hx
    have hz := add_nonneg (d.env.nn x hx) hg
    exact (H d x hx).trans (mul_le_mul_of_nonneg_right (by unfold L; linarith)
      (add_nonneg (add_nonneg hg hj) (rpow_nonneg hz _)))
  · have hz := add_nonneg (d.env.nn t ⟨by linarith [d.time.1],le_rfl⟩) hg
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith) (add_nonneg (sqrt_nonneg _) hz)

/-- The entire lattice and initial-layer argument, with the splitting
and pressure subtraction recorded separately as proof obligations. -/
theorem shell_energy (cal : CompactCylinderCalculus) (en : CutoffEnergyInequality)
    (half : HalfScaleNorms) (sob : BallSobolev)
    (hold : ∃ D : ℝ, 1 ≤ D ∧ HolderOnBalls D)
    (sp : TailSplitting) (pr : PressureRow) : ShellEnergy := by
  obtain ⟨W,hw,hW⟩ := kernel_bound
  obtain ⟨D,hd,hD⟩ := hold
  obtain ⟨S,hs,hS⟩ := sob
  obtain ⟨b,Q,C,hb,hq,hc,hP⟩ := profile_bound hW hw hd hD sp
  have hCS : 1 ≤ C+S := by linarith
  obtain ⟨L,hL,H⟩ := local_bootstrap cal en half pr hd hD hw hCS
  refine ⟨L,b,Q,hL,hb,hq,?_⟩
  intro a ha ha' u p hu
  obtain ⟨g,hg,hbgt,hprof⟩ := hP a ha ha' u p hu
  refine ⟨g,hg,hbgt,?_⟩
  intro R ε hr he _ hshell hlow t ht
  have ht' : t ∈ Ico (-1:ℝ) 0 := ⟨by linarith [ht.1],ht.2⟩
  obtain ⟨E,hE⟩ := exists_envelope (by linarith : 0 ≤ R) ht'.1
    (cal.total_cont u hu.velocity t ht')
  refine H (u := u) (p := p) (E := E) (R := R) (g := g) (a := a) (ε := ε) (t := t)
    ⟨hu,ht,hr,he,hw,hW,hCS,hg,⟨_,bounded_input (by norm_num : 1 ≤ (5/3:ℝ)) hbgt⟩,
      ?_,hshell,hlow,hE,?_⟩
  · intro x hx j
    exact (hprof x hx j).trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (sq_nonneg _) (hg j)))
  · intro x hx j hj
    exact (hS u hu.velocity j x (E x) ⟨hx.1,hx.2.trans_lt ht.2⟩ (hE.nn _ hx)
      (fun _ h => hE.kinetic_le hx hj h) (hE.dissipation_le hx hj)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (hE.nn _ hx))

end Counting
end CriticalFlow
