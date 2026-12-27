-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Inside.Signal
public import CriticalFlow.Inside.Spin

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Inside

open Real Propagation

open Regular

lemma time_scales {N Q D : ℝ} (hn : 64 ≤ N) (hq : N^4000 ≤ Q) (hd : 0 < D)
    (hd' : D ≤ N) :
    let d := delay N
    0 < d ∧ d+d ≤ (N^20)⁻¹ ∧ d ≤ ((N^10)^80)⁻¹ ∧ Q⁻¹ ≤ d/2 ∧
    8*D*(d⁻¹)^3 ≤ Q := by
  intro d
  have h : 2 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hp' : 0 < Q := lt_of_lt_of_le (by positivity) hq
  unfold d delay
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · have hh : 2 ≤ N^980 := h.trans (grow h (by decide))
    field_simp
    linarith only [hh]
  · rw [← pow_mul]
    exact inv_anti₀ (by positivity) (power_grows h (by decide))
  · have h₁ : 2*N^1000 ≤ Q := by
      calc
        _ ≤ N*N^1000 := by gcongr
        _ = N^1001 := by ring
        _ ≤ _ := (power_grows h (by decide)).trans hq
    field_simp
    linarith only [h₁]
  · rw [inv_inv]
    calc
      _ ≤ N*N*(N^1000)^3 := by gcongr; linarith
      _ = N^3002 := by ring
      _ ≤ _ := (power_grows h (by decide)).trans hq

def Sources (c : Constants) (X N Q : ℝ) : Prop :=
  ∀ {U P A R}, ∀ f : Flow c U P A R, A ≤ X → 16*c.L*(1+A)^4 ≤ X →
    2*c.B*A ≤ R → 2*c.B*(A/R) ≤ (N^3)⁻¹ → 4*Q ≤ R →
    ∀ {t s}, First f X t s → ∀ k : Site, ‖point k‖ < R/4 →
    8/N ≤ cost (clipped f) s 0 k → ∃ t₁ t₂, localSource U k Q s t₁ t₂ (R/4)

/-- Uniform source intervals for the local problem. Use the second
half of the smoothing interval, on which the signal persists. -/
theorem sources {c : Constants} {C M D B : ℝ}
    (m : MollifierBounds C) (hm : 0 < M) (var : Variation c M) (T : PotentialFacts B)
    (hd : 0 < D) (after : ∀ᶠ X in atTop, AfterSlice c D X) :
    ∀ᶠ X in atTop, ∀ N Q : ℝ, X^6 ≤ N → N^4000 ≤ Q → Sources c X N Q := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 after
  filter_upwards [combined_cost c,eventually_ge_atTop (64:ℝ),eventually_ge_atTop C,
    eventually_ge_atTop M,eventually_ge_atTop B,eventually_ge_atTop (B*(B+B^3)),
    eventually_ge_atTop D,eventually_ge_atTop L,eventually_ge_atTop bumpUpperConst,
    eventually_ge_atTop ballVolume] with X comb hx hC hM hB hB' hD hL' hb hv
  intro N Q hn hq U P A R f ha he hr hr' hrQ t s hf k hk hcost
  have hxN : X ≤ N := (grow (by linarith) (by decide : 1 ≤ 6)).trans hn
  have hn' := hx.trans hxN
  have hn₂ : 2 ≤ N := by linarith
  have hn₀ : 0 < N := by linarith
  have hK : N ≤ N^10 := grow hn₂ (by decide)
  obtain ⟨z,hz,hstart,hend,hex,hg,hj⟩ := marked_time hx f hf ha he comb hn k hk hcost
  have hz' : z ∈ Icc (-7/8:ℝ) 0 := ⟨by linarith [hf.start,hz.1],hz.2.le⟩
  have hz₀ : z ∈ Icc (-1:ℝ) 0 := ⟨by linarith [hz'.1],hz'.2⟩
  obtain ⟨y,hy,hsig⟩ := signal hn' (hv.trans hxN) m (hC.trans hxN) f hr' hk hz₀ hex hj
  have hys : y ∈ ball (0:Space) (R/2) := by
    have ht := dist_triangle y (point k) 0
    rw [dist_zero_right (point k)] at ht
    rw [mem_ball] at hy ⊢
    linarith [f.data.hR100]
  have hball := fits f.data.hR100 hys (by linarith [(small_scales hn').2.1] : scale N ≤ 1)
  obtain ⟨hp,hmar,hlen,hq',hbnd⟩ := time_scales hn' hq hd (hD.trans hxN)
  have htop : z+delay N ≤ 0 := by linarith
  have hder := after_interval (hL _ (hL'.trans (hxN.trans hK))) hd (hn₂.trans hK) f
    (ha.trans (hxN.trans hK)) hr hz' (by rw [← pow_mul]; exact hg) hp hlen htop
  refine ⟨z+delay N/2,z+delay N,by linarith,by linarith,by linarith,?_⟩
  intro σ hσ
  have hσ' : σ ∈ Icc (-1:ℝ) 0 := ⟨by linarith [hσ.1,hz₀.1],hσ.2.trans htop⟩
  have hdist : |z-σ| ≤ delay N := by rw [abs_le]; constructor <;> linarith [hσ.1,hσ.2]
  have hsamp := persist hn' (hb.trans hxN) hm (hM.trans hxN) var f (ha.trans hxN)
    hr' hball hz₀ hsig hσ' hdist (by positivity : 0 ≤ (N^3)⁻¹) le_rfl
  exact ⟨fun x hx => (hder σ hσ x (ball_subset_ball (by linarith [f.data.hR100] :
    R/4 ≤ R/2) hx)).trans hbnd,source_spin hn' T (hB.trans hxN) (hB'.trans hxN)
      hq hrQ f (ha.trans hxN) hk hy hσ' hsamp⟩

end Inside
end CriticalFlow
