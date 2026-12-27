-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.ClearSite

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

def ClearRegion (c : Constants) (μ X Y N : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 2*c.B*A ≤ R →
    2*c.B*(A/R) ≤ (Y^3)⁻¹ → ∀ {t s}, First f X t s → ∀ {D}, Marked (clipped f) s 0 N D →
    ∀ σ ∈ Icc s 0, ∀ x ∈ ball (0:Space) (R/4), Clear D x →
      ‖U σ x‖ ≤ μ ∧ √(gradSq (U σ) x) + jet U 2 σ x ≤ N

theorem clear_region {c : Constants} {μ C M : ℝ} (hμ : 0 < μ)
    (int : InteriorEstimate) (hc : 0 < C) (check : ∀ᶠ X in atTop, Checked c C X)
    (hm : 0 < M) (var : Variation c M) :
    ∀ᶠ X in atTop, ∀ Y N : ℝ, Y = X^300 → Y^2000 ≤ N → ClearRegion c μ X Y N := by
  obtain ⟨D,hd,der⟩ := derivative_at int hc
  obtain ⟨W,hw,row⟩ := kernel_bound
  obtain ⟨L,hL⟩ := eventually_atTop.1 check
  filter_upwards [eventually_ge_atTop (64:ℝ),eventually_ge_atTop M,eventually_ge_atTop D,
    eventually_ge_atTop (4/μ),eventually_ge_atTop (625*W*8),eventually_ge_atTop bumpUpperConst,
    eventually_ge_atTop ballVolume,eventually_ge_atTop L] with X hx hM hD hμ' hW hb hv hL'
  intro Y N hy hn U P A R f ha hr hr' t s hf F hmark σ hσ x hx' hclear
  have hxy : X ≤ Y := by rw [hy]; exact grow (by linarith) (by decide)
  have hy' := hx.trans hxy
  have hy₂ : 2 ≤ Y := by linarith
  have hp : 0 < Y := by linarith
  have hn' := (power_grows hy₂ (by decide : 85 ≤ 2000)).trans hn
  have hmu : 4/Y ≤ μ := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ hμ).mp (hμ'.trans hxy)
  have hR := f.data.hR100
  have hg (y : Space) (hy' : y ∈ ball x 1) : SizeBound U σ y ≤ Y^121 := by
    let r := (Y^40)⁻¹
    have hpos : 0 < r := by unfold r; positivity
    have hle : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h₁ := preliminary f hf hx hy ha hr (hv.trans hxy) hw (hW.trans hxy)
      row hn' (hL _ (hL'.trans hxy)) hmark hx' hclear hσ hy'
    have h₂ : Ioc (σ-(r/2)^2) σ ⊆ Icc (-1:ℝ) 0 := by
      intro z hz
      exact ⟨by nlinarith [hf.start,hσ.1,hz.1],hz.2.trans hσ.2⟩
    have h₃ : ball y (r/2) ⊆ ball (0:Space) (2*R) := by
      intro z hz
      rw [mem_ball] at hx' hy' hz ⊢
      linarith [dist_triangle z y x,dist_triangle z x 0]
    refine (der f.data.sol hpos hle h₂ h₃ h₁).trans ?_
    unfold r
    calc
      _ ≤ Y/((Y^40)⁻¹)^3 := div_le_div_of_nonneg_right (hD.trans hxy) (by positivity)
      _ = _ := by field_simp
  refine ⟨clear_velocity hy' hmu (hb.trans hxy) hm (hM.trans hxy) var hw (hW.trans hxy)
    row hn f (ha.trans hxy) hr' hf.start (by linarith [hf.stop]) hmark hx' hclear hσ hg,?_⟩
  have h := hg x (mem_ball_self one_pos)
  unfold SizeBound at h
  exact (show √(gradSq (U σ) x) + jet U 2 σ x ≤ Y^121 by linarith [norm_nonneg (U σ x)]).trans
    ((power_grows hy₂ (by decide)).trans hn)

end Inside
end CriticalFlow
