-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Frame

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

/-- Stability and smoothing estimates obtained earlier in Section 2. -/
def SmoothTimes (c C : ℝ) :=
  ∀ {u v p J a₀ M}, Decomposition u v p J a₀ M → 0 ≤ a₀ → a₀ ≤ 1 → 0 ≤ M →
    ∀ s K d : ℝ, -(7/8) ≤ s → s < 0 → 2 ≤ K →
    Integrable (gradSq ((u-v) s)) volume → √(gradMass (u-v) s) ≤ K →
    0 < d → d ≤ c*K^(-4:ℝ) → s+d < 0 →
    (∀ t ∈ Icc (s+d/2) (s+d), ∀ x : Space,
      ‖u t x‖ + √(gradSq (u t) x) + jet u 2 t x ≤ 3*C*d^(-(3/2):ℝ)) ∧
    (∀ h ∈ Icc 0 d, ∀ k : Site, MemLp ((u-v) (s+h) - (u-v) s) 3
        (volume.restrict (ball (point k) 2)) ∧
      lpNorm ((u-v) (s+h) - (u-v) s) 3 (volume.restrict (ball (point k) 2)) ≤
        C*K^2*h^(1/4:ℝ))

theorem smooth_times (sob : Sobolev3D) (heat : HeatSemigroup3D)
    (oseen : OseenPropagator3D) (duh : DuhamelDifference) (int : InteriorEstimate) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ SmoothTimes c C := by
  obtain ⟨c,C,hc,_,hC,H⟩ := regular_interval_derivatives sob heat oseen duh int
  refine ⟨c,C,hc,hC,?_⟩
  intro u v p J a₀ M dec ha ha' hm s K d hs hs' hk hi hg hd hlen hend
  have hsub : Icc s (s+d) ⊆ Ioc (-1:ℝ) 0 ∩ J := by
    intro t ht
    have ht' : t ∈ Ioo (-1:ℝ) 0 := ⟨by linarith [ht.1],ht.2.trans_lt hend⟩
    exact ⟨Ioo_subset_Ioc_self ht',dec.on_open ht'⟩
  obtain ⟨h₁,h₂⟩ := H u v p J a₀ M s K d dec.flow dec.mild ha ha' hm
    (fun _ ht => dec.energy_le ht) hs hs' hk hi hg hd hlen hsub
  exact ⟨fun t ht x => (h₁ t ht x).2.2.2.2,
    fun h hh k => ⟨(h₂ h hh k).1,(h₂ h hh k).2.1⟩⟩

/-- Selection on a marked cube, with both margins, polynomial
derivative estimates and a uniform nearby vorticity source. -/
theorem marked_source {c C D : ℝ} (hc : 0 < c) (hC : 0 < C) (T : SmoothTimes c C)
    (pot : PotentialFacts D)
    {u v p J a₀ M} (dec : Decomposition u v p J a₀ M) (hm : 0 ≤ M)
    {s b N P : ℝ} (ha : 0 ≤ a₀) (ha' : a₀ ≤ 1) (hab : 2*a₀ ≤ b/2)
    (hda : D^2*a₀ ≤ b/4) (hs : -(3/4) ≤ s) (hs' : s ≤ 0)
    (hn : 2 ≤ N) (hmn : M ≤ N) (hnc : c⁻¹ ≤ N) (hnC : C ≤ N)
    (hnb : 4*D^2 ≤ b*N) (hnd : 2*(D*(D+D^3)) ≤ N)
    (hp : sourceCost N ≤ P)
    (k : Site)
    (hi : IntegrableOn (expense u k b) (Ioo s 0))
    (hi' : IntegrableOn (fun y => expense u k b y ^ (10/9:ℝ)) (Ioo s 0))
    (he : 8/N ≤ ∫ y in Ioo s 0, expense u k b y)
    (he' : ∫ y in Ioo s 0, expense u k b y^(10/9:ℝ) ≤ N) :
    ∃ t₁ t₂, sourceInterval u k P s t₁ t₂ := by
  have h₀ : -1 ≤ s := by linarith
  obtain ⟨hgi,hgb,hga⟩ := dec.grad_slices h₀
  have he₀ (y : ℝ) (_ : y ∈ Ioo s 0) : 0 ≤ expense u k b y :=
    pow_nonneg lpNorm_nonneg _
  obtain ⟨y,hy,hg,hstart,hend,hlow,hbound⟩ :=
    select_time h₀ hs' hn he₀ (fun _ _ => gradMass_nn _ _) hga hi hi' hgi he he' (hgb.trans hmn)
  obtain ⟨hd,hmargin,hsmall,hcont,hder,hp',hpR,_⟩ := source_scale hn hc hnc hC hnC hp
  let d := sourceLength N
  have hpos : 0 < N := by linarith
  have hK : 2 ≤ N^10 := hn.trans (grow hn (by decide))
  have hgK : √(gradMass (u-v) y) ≤ N^10 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← pow_mul]
    exact hbound
  have hy' : y ∈ Ioo (-1:ℝ) 0 := ⟨h₀.trans_lt hy.1,hy.2⟩
  have hyend : y+d < 0 := by unfold d; linarith
  obtain ⟨h₁,h₂⟩ := T dec ha ha' hm y (N^10) d (by linarith [hy.1]) hy.2 hK hg hgK hd
    hsmall hyend
  refine ⟨y+d/2,y+d,?_,?_,?_,?_⟩
  · unfold d; linarith
  · unfold d; linarith
  · unfold d; linarith
  intro t ht
  refine ⟨fun x => (h₁ t ht x).trans hder,?_⟩
  have hh : t-y ∈ Icc 0 d := by
    change y+d/2 ≤ t ∧ t ≤ y+d at ht
    have : 0 < d := hd
    constructor <;> linarith
  obtain ⟨hdiff,hdiff'⟩ := h₂ (t-y) hh k
  rw [add_sub_cancel] at hdiff hdiff'
  have ht' : t ∈ Ioo (-1:ℝ) 0 := ⟨by linarith [hh.1,hy'.1],ht.2.trans_lt hyend⟩
  have hyv := Ioo_subset_Ioc_self hy'
  have htv := Ioo_subset_Ioc_self ht'
  have htu := dec.on_open ht'
  have hty : t ∈ Ioc (-1:ℝ) 0 ∩ J := ⟨htv,htu⟩
  obtain ⟨_,_,hst⟩ := local_excess_stability
    (dec.flow.continuous_slice (dec.on_open hy')) (dec.flow.continuous_slice htu) ha hab
    (dec.mild.2.1 _ hyv) (dec.mild.2.1 _ htv) hdiff
  apply spin_lower pot hn ha hda hnb hnd hpR (dec.flow.smooth_at htu)
    (fun z => dec.flow.solenoidal _ htu z trivial) (dec.velocity_cont htv)
    (dec.mild.2.1 _ htv) (dec.remainder_mem hty) ((dec.energy_le hty).2.trans hmn)
  have hx : N⁻¹ ≤ excessNorm (u y) b (unitCube k) := excess_threshold hn hlow
  have hz := hdiff'.trans (hcont (t-y) hh)
  change excessNorm (u y) b (unitCube k) - lpNorm ((u-v) t - (u-v) y) 3
    (volume.restrict (ball (point k) 2)) ≤ excessNorm (u t) (b/2) (unitCube k) at hst
  linarith only [hz,hx,hst]

end Regular
end CriticalFlow
