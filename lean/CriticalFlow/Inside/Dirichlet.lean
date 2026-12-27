-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Budget

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

def localDir (f : Flow c U P A R) (k : Site) (s : ℝ) :=
  ∫ x in ball (point k) 2, gradSq (f.V s) x

theorem localDir_nn (f : Flow c U P A R) (k : Site) (s : ℝ) : 0 ≤ localDir f k s :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem localDir_int (f : Flow c U P A R) {k : Site} (hk : ‖point k‖ < R/4) :
    IntegrableOn (localDir f k) (Icc (-1) 0) := by
  have hsub : closedBall (point k) 2 ⊆ ball (0:Space) (2*R) := by
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    have h := dist_triangle y (point k) 0
    rw [dist_zero_right (point k)] at h
    linarith [f.data.hR100]
  have hcont : ContinuousOn (fun z : ℝ × Space => gradSq (f.V z.1) z.2)
      (Icc (-1) 0 ×ˢ ball 0 (2*R)) :=
    continuousOn_finsetSum _ fun i _ =>
      ((Short.smooth_dx (by norm_num) isOpen_ball f.data.V_smooth i).continuousOn.norm.pow 2)
  have hi : Integrable (fun z : ℝ × Space => gradSq (f.V z.1) z.2)
      ((volume.restrict (Icc (-1) 0)).prod (volume.restrict (ball (point k) 2))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ Space]
    exact ((hcont.mono (prod_mono Subset.rfl hsub)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (prod_mono Subset.rfl ball_subset_closedBall)
  exact hi.integral_prod_left

def CombinedCost (c : Constants) (X : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 16*c.L*(1+A)^4 ≤ X →
    ∀ {t s}, First f X t s → ∀ k : Site, ‖point k‖ < R/4 →
    (∫ σ in Ioo s 0, dirichlet f σ + localDir f k σ) ≤ X^6

theorem combined_cost (c : Constants) : ∀ᶠ X in atTop, CombinedCost c X := by
  obtain ⟨M,hM⟩ := c.riesz.cz_bound
  obtain ⟨D,hD,H⟩ := Short.exists_short_time_local_energy M c.B c.E c.D
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop (64:ℝ)] with X hd hx
  intro U P A R f ha he t s hf k hk
  have hr := f.data.hR100
  have ht := hf.range
  have h₀ : 0 < -t := by linarith [ht.2]
  have hX : 0 < X := by linarith
  have hX₀ : 2 ≤ X := by linarith
  have ha₀ : 0 < A := by linarith [f.data.hA]
  have hsub : Ioo s 0 ⊆ Icc t 0 := by
    have hp := (duration_bounds hx).1
    intro z hz
    exact ⟨by linarith [hz.1,hf.offset],hz.2.le⟩
  have hsub' : Icc t 0 ⊆ Icc (-1:ℝ) 0 := Icc_subset_Icc_left (by linarith [ht.1])
  have hsi := hsub.trans hsub'
  have hdir : IntegrableOn (dirichlet f) (Icc (-1) 0) := f.data.local_energy.2.1
  have hgrad := localDir_int f hk
  have h₁ := H f.data hM (show t ∈ Icc (-7/8:ℝ) 0 by constructor <;> linarith [ht.1,ht.2])
    hX.le (hf.gradient.trans (by nlinarith : X ≤ X^2)) h₀ (by linarith)
    (show point k ∈ ball (0:Space) (R/2) by rw [mem_ball,dist_zero_right]; linarith)
    (by norm_num : (0:ℝ) < 2) le_rfl
  have hg := h₁.2
  rw [add_neg_cancel] at hg
  have hdiss : ∫ σ in Ioo s 0, dirichlet f σ ≤ c.L*(1+A)^4 :=
    (setIntegral_mono_set hdir (Eventually.of_forall (dirichlet_nn f))
      (Eventually.of_forall hsi)).trans f.data.local_energy.2.2
  have hlocal : ∫ σ in Ioo s 0, localDir f k σ ≤ 20*X^4 := by
    refine (setIntegral_mono_set (hgrad.mono_set hsub') (Eventually.of_forall (localDir_nn f k))
      (Eventually.of_forall hsub)).trans (hg.trans ?_)
    calc
      _ ≤ X*((X+X)^2*2^2+(X^2+X^3)*1/2+X^3*1) := by
        have hle : -t ≤ 1 := by linarith [ht.1]
        gcongr
      _ ≤ _ := by linarith only [power_grows hX₀ (by decide : 3 ≤ 4),pow_pos hX 4]
  rw [integral_add (hdir.mono_set hsi) (hgrad.mono_set hsi)]
  have hbig : 64*X^4 ≤ X^6 := by
    calc
      _ ≤ X^2*X^4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  linarith [grow hX₀ (by decide : 1 ≤ 4)]

theorem marked_time {X t s N : ℝ} (hx : 64 ≤ X)
    (f : Flow c U P A R) (hf : First f X t s)
    (hX : A ≤ X) (hL : 16*c.L*(1+A)^4 ≤ X)
    (comb : CombinedCost c X) (hn : X^6 ≤ N)
    (k : Site) (hk : ‖point k‖ < R/4)
    (hc : 8/N ≤ cost (clipped f) s 0 k) :
    ∃ z ∈ Ioo s 0, s+(N^20)⁻¹ ≤ z ∧ z ≤ -(N^20)⁻¹ ∧
      N⁻¹ ≤ expense (clipped f) k 0 z ∧ dirichlet f z ≤ N^20 ∧ localDir f k z ≤ N^20 := by
  have hs : -1 ≤ s := by linarith [hf.start]
  have hs' : s ≤ 0 := by linarith [hf.stop]
  have hsi : Ioo s 0 ⊆ Icc (-1:ℝ) 0 := Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs)
  have hX₀ : 2 ≤ X := by linarith
  have ha₀ := f.data.hA
  have hA : A^4 ≤ N := (pow_le_pow_left₀ (by linarith) hX 4).trans
    ((power_grows hX₀ (by decide)).trans hn)
  have hbudget := clipped_budget f hs hs' hA
  have hgrad : IntegrableOn (dirichlet f) (Icc (-1) 0) := f.data.local_energy.2.1
  have hg : IntegrableOn (fun σ => dirichlet f σ + localDir f k σ) (Ioo s 0) :=
    (hgrad.add (localDir_int f hk)).mono_set hsi
  obtain ⟨z,hz,_,hz₁,hz₂,hz₃,hz₄⟩ :=
    select_time (P := fun _ => True) hs hs' (hX₀.trans ((grow hX₀ (by decide : 1 ≤ 6)).trans hn))
      (fun _ _ => pow_nonneg lpNorm_nonneg _)
      (fun _ _ => add_nonneg (dirichlet_nn _ _) (localDir_nn _ _ _)) (Eventually.of_forall fun _ => trivial)
      (hbudget.integrable k) (hbudget.power k) hg hc (budget_single hbudget k)
      ((comb f hX hL hf k hk).trans hn)
  exact ⟨z,hz,hz₁,hz₂,hz₃,(le_add_of_nonneg_right (localDir_nn _ _ _)).trans hz₄,
    (le_add_of_nonneg_left (dirichlet_nn _ _)).trans hz₄⟩

end Inside
end CriticalFlow
