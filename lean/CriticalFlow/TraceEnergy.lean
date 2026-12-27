-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Trace

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- The squared distance computed by a single linear test on a measurable set. -/
theorem polarization {f g : Space → Space} {E : Set Space} (he : MeasurableSet E)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    2 * pairing f (E.indicator g) = energy f E + energy g E - energy (f-g) E := by
  have hpair : pairing f (E.indicator g) = ∫ x in E, inner ℝ (f x) (g x) := by
    rw [← integral_indicator he]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have hf' : IntegrableOn (fun x => ‖f x‖^2) E volume := hf.norm.integrable_sq.integrableOn
  have hg' : IntegrableOn (fun x => ‖g x‖^2) E volume := hg.norm.integrable_sq.integrableOn
  have hd' : IntegrableOn (fun x => ‖(f-g) x‖^2) E volume :=
    (hf.sub hg).norm.integrable_sq.integrableOn
  have hsum : IntegrableOn (fun x => ‖f x‖^2 + ‖g x‖^2) E volume := by
    simpa only [Pi.add_def] using hf'.add hg'
  unfold energy
  rw [hpair,← integral_const_mul,← integral_add hf' hg',← integral_sub hsum hd']
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.sub_apply,norm_sub_sq_real]
  ring

/-- On the region of strong local compactness, the lower bound passes
to the weak limit. This uses a late member of the Cauchy subsequence as
a fixed L² test. -/
theorem trace_energy (compact : LocalCompactness) {T a L K : ℝ}
    {u : Velocity} {p : Pressure} {v : Space → Space} {E : Set Space}
    {I : Set ℝ} (ha : a < T) (hu : ClassicalFlow u p I) (haI : Ioo a T ⊆ I) (hv : weakTrace u T v)
    (he : IsCompact E) (h : ∀ s ∈ Ioo a T, L ≤ energy (u s) E ∧
      ∀ x ∈ E, ∀ y ∈ ball x 1, ‖u s y‖ + Real.sqrt (gradSq (u s) y) ≤ K) :
    L ≤ energy v E := by
  obtain ⟨t,_,ht,htend⟩ := exists_seq_strictMono_tendsto' ha
  have hm (n : ℕ) := haI (ht n)
  obtain ⟨σ,hσ,hC⟩ := compact (fun n => u (t n)) E K he
    (fun n => hu.smooth_at (hm n)) (fun n => (h _ (ht n)).2)
  have ht' : Tendsto (fun n => t (σ n)) atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend.comp hσ.tendsto_atTop,Eventually.of_forall fun n => (ht _).2⟩
  by_contra! hbad
  let ε := (L - energy v E)/2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := hC ε hε
  let f := u (t (σ N))
  have hf : MemLp f 2 volume := hu.l2_at (hm _)
  have hφ := hf.indicator he.measurableSet.nullMeasurableSet
  have hlim : Tendsto (fun n => 2 * pairing (u (t (σ n))) (E.indicator f))
      atTop (𝓝 (2 * pairing v (E.indicator f))) :=
    ((hv.2 _ hφ).comp ht').const_mul 2
  have hle : L + energy f E - ε ≤ 2 * pairing v (E.indicator f) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [polarization he.measurableSet (hu.l2_at (hm _)) hf]
    have hc : energy (u (t (σ n))-f) E ≤ ε := hN n N hn le_rfl
    linarith [(h _ (ht (σ n))).1]
  rw [polarization he.measurableSet hv.1 hf] at hle
  have hnn : 0 ≤ energy (v-f) E := integral_nonneg fun _ => sq_nonneg _
  unfold ε at hle
  linarith

end CriticalFlow
