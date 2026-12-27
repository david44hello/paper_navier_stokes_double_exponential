-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Smoothing

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}

lemma dirichlet_nn (f : Flow c U P A R) (s : ℝ) : 0 ≤ dirichlet f s :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma first_time (f : Flow c U P A R) {X : ℝ} (hx : 64 ≤ X)
    (he : 16*c.L*(1+A)^4 ≤ X) :
    ∃ t ∈ Icc (-3/4:ℝ) (-5/8), dirichlet f t ≤ X := by
  let J := Icc (-3/4:ℝ) (-5/8)
  have hsub : J ⊆ Icc (-1:ℝ) 0 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hi : IntegrableOn (dirichlet f) (Icc (-1:ℝ) 0) := f.data.local_energy.2.1
  have hle : ∫ t in J, dirichlet f t ≤ c.L*(1+A)^4 :=
    (setIntegral_mono_set hi (Eventually.of_forall (dirichlet_nn f))
      (Eventually.of_forall hsub)).trans f.data.local_energy.2.2
  by_contra! hnone
  have h₁ : ∫ _t in J, X ≤ ∫ t in J, dirichlet f t :=
    setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (hi.mono_set hsub) measurableSet_Icc (fun t ht => (hnone t ht).le)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num)] at h₁
  linarith

def duration (X : ℝ) := (X^80)⁻¹
def earlySize (X : ℝ) := X^250

structure First (f : Flow c U P A R) (X t s : ℝ) : Prop where
  range : t ∈ Icc (-3/4:ℝ) (-5/8)
  gradient : dirichlet f t ≤ X
  offset : s = t+3*duration X/4
  start : -(3/4) ≤ s
  stop : s ≤ -(9/16)
  early : ∀ σ ∈ Icc (s-duration X/4) (s+duration X/4), ∀ y ∈ ball (0:Space) (R/2),
    SizeBound U σ y ≤ earlySize X

lemma duration_bounds {X : ℝ} (hx : 64 ≤ X) :
    0 < duration X ∧ duration X ≤ 1/64 := by
  have hn : 2 ≤ X := by linarith
  have hp : 0 < X := by linarith
  unfold duration
  rw [one_div]
  exact ⟨by positivity,inv_anti₀ (by norm_num) (hx.trans (grow hn (by decide)))⟩

theorem first_interval {D X : ℝ} (after : AfterSlice c D X) (hd : 0 < D)
    (hx : 64 ≤ X) (hD : D ≤ X) (hA : A ≤ X) (hL : 16*c.L*(1+A)^4 ≤ X)
    (f : Flow c U P A R) (hr : 2*c.B*A ≤ R) :
    ∃ t s : ℝ, First f X t s := by
  obtain ⟨t,ht,hg⟩ := first_time f hx hL
  obtain ⟨h₁,h₂⟩ := duration_bounds hx
  let s := t+3*duration X/4
  have hs : -(3/4) ≤ s := by unfold s; linarith [ht.1]
  have hs' : s ≤ -(9/16) := by unfold s; linarith [ht.2]
  have hnh : 2 ≤ X := by linarith
  have hx' : 0 < X := by linarith
  have h := after_interval after hd hnh f hA hr
    (show t ∈ Icc (-7/8:ℝ) 0 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (hg.trans (grow hnh (by decide))) h₁ le_rfl (by linarith [ht.2])
  refine ⟨t,s,ht,hg,rfl,hs,hs',?_⟩
  intro σ hσ y hy
  have hσ' : σ ∈ Icc (t+duration X/2) (t+duration X) := by
    unfold s at hσ
    constructor <;> linarith [hσ.1,hσ.2]
  refine (h σ hσ' y hy).trans ?_
  unfold duration earlySize
  rw [inv_inv]
  calc
    _ ≤ X*X*(X^80)^3 := by gcongr; linarith
    _ = X^242 := by ring
    _ ≤ X^250 := power_grows hnh (by decide)

end Inside
end CriticalFlow
