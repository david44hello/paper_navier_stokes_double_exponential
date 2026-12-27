-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Harmonic
public import CriticalFlow.Epoch.SourceScale
public import CriticalFlow.BallAnalysis

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

theorem split_mean {C : ℝ} (T : PotentialFacts C)
    {k : Site} {N b a : ℝ} (hn : 2 ≤ N) (ha : 0 ≤ a)
    (ha' : C^2*a ≤ b/4) (hb : 4*C^2 ≤ b*N)
    {u v : Space → Space} (hu : Continuous u) (hv : Continuous v)
    (hv' : ∀ y, ‖v y‖ ≤ a) (hw : MemLp (u-v) 2 volume) (he : energy (u-v) univ ≤ N) :
    C*meanSize u k (N^4) ≤ b/2 := by
  have hp : 0 < N := by linarith
  have hc := zero_le_one.trans T.one
  have hr : 1 ≤ N^4 := one_le_pow₀ (by linarith)
  have hi : IntegrableOn v (ball (point k) (N^4)) :=
    (hv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hw' : IntegrableOn (u-v) (ball (point k) (N^4)) :=
    ((hu.sub hv).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hmean : meanSize u k (N^4) ≤ meanSize v k (N^4) + meanSize (u-v) k (N^4) := by
    unfold meanSize
    rw [← mul_add,← integral_add hi.norm hw'.norm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hu' : IntegrableOn u (ball (point k) (N^4)) :=
      (hu.continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    apply integral_mono hu'.norm (hi.norm.add hw'.norm)
    intro y
    change ‖u y‖ ≤ ‖v y‖ + ‖u y-v y‖
    linarith [norm_sub_norm_le (u y) (v y)]
  have h₂ : √(energy (u-v) univ) ≤ N := sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have hm : C*(C*√(energy (u-v) univ)/N^4) ≤ b/4 := by
    calc
      _ ≤ C*(C*N/N^4) := by gcongr
      _ = C^2/N^3 := by field_simp
      _ ≤ C^2/N := div_le_div_of_nonneg_left (sq_nonneg _) hp (grow hn (by decide))
      _ ≤ b/4 := by rw [div_le_div_iff₀ hp (by norm_num)]; linarith
  have h := hmean.trans (add_le_add (T.infinity k _ v a hr ha (fun y _ => hv' y))
    (T.two k _ _ hr hw))
  linarith only [mul_le_mul_of_nonneg_left h hc,ha',hm]

theorem spin_lower {C : ℝ} (T : PotentialFacts C)
    {k : Site} {N b a P : ℝ} (hn : 2 ≤ N) (ha : 0 ≤ a)
    (ha' : C^2*a ≤ b/4) (hb : 4*C^2 ≤ b*N)
    (hk : 2*(C*(C+C^3)) ≤ N) (hp : N^4 ≤ P)
    {u v : Space → Space} (hu : ContDiff ℝ ∞ u) (hd : ∀ y, divV u y = 0)
    (hv : Continuous v) (hv' : ∀ y, ‖v y‖ ≤ a)
    (hw : MemLp (u-v) 2 volume) (he : energy (u-v) univ ≤ N)
    (hl : N⁻¹/2 ≤ excessNorm u (b/2) (unitCube k)) :
    P⁻¹ ≤ energy (curl u) (ball (point k) P) := by
  have hn' : 0 < N := by linarith
  have hr : 4 ≤ N^4 := by nlinarith [power_grows hn (by decide : 2 ≤ 4)]
  have hi (r : ℝ) : IntegrableOn u (ball (point k) r) :=
    (hu.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hcurl : Continuous (curl u) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ((T.vector x 1 u hu.contDiffOn (fun _ _ => hd _)).1.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have hj (r : ℝ) : IntegrableOn (fun y => ‖curl u y‖^2) (ball (point k) r) :=
    ((hcurl.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hh := split_mean T (k := k) hn ha ha' hb hu.continuous hv hv' hw he
  have hlow := hl.trans (excess_spin T hr hu.contDiffOn (hi _) (hj _) (fun _ _ => hd _)
    (measurableSet_unitCube k) (unitCube_subset_ball_two k) hh)
  have hpos : 0 ≤ spin u k (N^4) := sqrt_nonneg _
  have hsq : (N^2)⁻¹ ≤ spin u k (N^4) := by
    have h : N⁻¹ ≤ N*spin u k (N^4) := by
      linarith only [hlow,mul_le_mul_of_nonneg_right hk hpos]
    calc
      _ = N⁻¹ / N := by field_simp
      _ ≤ _ := (div_le_iff₀ hn').mpr (by rwa [mul_comm])
  have he' : 0 ≤ energy (curl u) (ball (point k) (N^4)) := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ (N^4)⁻¹ := inv_anti₀ (by positivity) hp
    _ = ((N^2)⁻¹)^2 := by rw [inv_pow,← pow_mul]
    _ ≤ spin u k (N^4)^2 := pow_le_pow_left₀ (by positivity) hsq _
    _ = energy (curl u) (ball (point k) (N^4)) := sq_sqrt he'
    _ ≤ _ := setIntegral_mono_set (hj P) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball hp))

end Regular
end CriticalFlow
