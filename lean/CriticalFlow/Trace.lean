-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.WeakTest

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

open Real

/-- Lipschitz bounds on a dense class of tests and a weakly convergent
subsequence identify the limit of every L² pairing from below. -/
theorem trace_exists (en : EnergyInequality) (bal : WeakBalance)
    (density : HelmholtzDensity) (weak : WeakCompactness)
    {u : Velocity} {p : Pressure} {T : ℝ} (ht : 0 < T) (hu : ClassicalFlow u p (Ico 0 T)) :
    ∃ v, weakTrace u T v := by
  obtain ⟨t,_,hm,htend⟩ := exists_seq_strictMono_tendsto' ht
  have hmem (n : ℕ) := Ioo_subset_Ico_self (hm n)
  obtain ⟨v,σ,hv,hσ,hlim⟩ := weak (fun n => u (t n)) (fun n => hu.l2_at (hmem n))
    ⟨energy (u 0) univ,fun n => en _ _ _ ht hu _ (hmem n)⟩
  refine ⟨v,hv,?_⟩
  intro ψ hψ
  change Tendsto (fun s => pairing (u s) ψ) (𝓝[<] T) (𝓝 (pairing v ψ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := √(energy (u 0) univ)
  have hM : 0 ≤ M := sqrt_nonneg _
  let δ := ε / (8*(M+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨φ,hφ,happrox⟩ := density ψ hψ δ hδ
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) :
      dist (pairing (u s) ψ) (pairing (u s) φ) < ε/8 := by
    rw [Real.dist_eq]
    have ha := happrox (u s) (hu.smooth_at hs) (hu.l2_at hs) (hu.solenoidal s hs · trivial)
    have hb : √(energy (u s) univ) ≤ M := sqrt_le_sqrt (en _ _ _ ht hu s hs)
    apply lt_of_le_of_lt (ha.trans (mul_le_mul_of_nonneg_left hb hδ.le))
    unfold δ
    field_simp
    linarith
  obtain ⟨L,hL,hl⟩ := test_lipschitz en bal ht hu hφ
  let r := ε / (8*(L+1))
  have hr : 0 < r := by unfold r; positivity
  have hat := (Metric.tendsto_nhds.mp (htend.comp hσ.tendsto_atTop) r hr).and
    (Metric.tendsto_nhds.mp (hlim ψ hψ) (ε/4) (by positivity))
  obtain ⟨n,hn,hn'⟩ := hat.exists
  let s₀ := t (σ n)
  change dist s₀ T < r at hn
  change dist (pairing (u s₀) ψ) (pairing v ψ) < ε/4 at hn'
  have h₀ : s₀ ∈ Ioo 0 T := hm _
  have hA := hd s₀ (hmem (σ n))
  filter_upwards [Ioo_mem_nhdsLT ht,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds T hr)] with s hs hsr
  have hB := hd s (Ioo_subset_Ico_self hs)
  have hC : dist (pairing (u s) φ) (pairing (u s₀) φ) ≤ ε/4 := by
    have hsr' := mem_ball.mp hsr
    have hdist : dist s s₀ ≤ 2*r := by linarith [dist_triangle s T s₀,dist_comm T s₀]
    apply (hl _ h₀ s hs).trans
    apply (mul_le_mul_of_nonneg_left hdist hL).trans
    unfold r
    field_simp
    linarith
  rw [Real.dist_eq] at hA hB hC hn' ⊢
  rcases abs_lt.mp hA with ⟨h₁,h₂⟩
  rcases abs_lt.mp hB with ⟨h₃,h₄⟩
  rcases abs_le.mp hC with ⟨h₅,h₆⟩
  rcases abs_lt.mp hn' with ⟨h₇,h₈⟩
  apply abs_lt.mpr
  constructor <;> linarith

end CriticalFlow
