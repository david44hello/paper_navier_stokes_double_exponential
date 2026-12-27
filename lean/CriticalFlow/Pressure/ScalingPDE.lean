-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Pressure.Differential

@[expose] public section
noncomputable section

namespace CriticalFlow.PressureAnalysis

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace Interval Pointwise

/-! ## Section 2: Parabolic rescaling and the Navier–Stokes pressure Poisson equation -/

/-- Parabolic velocity rescaling `U(s, y) = r u(t + r² s, x + r y)`. -/
def rescaleVelocity (x : Space) (t r : ℝ) (u : Velocity) : Velocity :=
  fun s y => r • u (t + r ^ 2 * s) (x + r • y)

/-- Parabolic pressure rescaling `P(s, y) = r² p(t + r² s, x + r y)`. -/
def rescalePressure (x : Space) (t r : ℝ) (p : Pressure) : Pressure :=
  fun s y => r ^ 2 * p (t + r ^ 2 * s) (x + r • y)

lemma rescale_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {x y : Space} {r : ℝ}
    (hf : DifferentiableAt ℝ f (x + r • y)) (i : Fin 3) :
    dx (fun z => f (x + r • z)) i y = r • dx f i (x + r • y) := by
  have haff : HasFDerivAt (fun z : Space => x + r • z)
      (r • ContinuousLinearMap.id ℝ Space) y := by
    simpa only [Pi.add_def, Pi.smul_def, id_eq, zero_add] using (hasFDerivAt_const (𝕜 := ℝ) x y).add ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
  have hcomp : HasFDerivAt (fun z => f (x + r • z))
      ((fderiv ℝ f (x + r • y)).comp (r • ContinuousLinearMap.id ℝ Space)) y :=
    hf.hasFDerivAt.comp y haff
  rw [dx, hcomp.fderiv]
  simp [dx]

lemma rescale_smul_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c r : ℝ) {f : Space → E} {x y : Space}
    (hf : DifferentiableAt ℝ f (x + r • y)) (i : Fin 3) :
    dx (fun z => c • f (x + r • z)) i y = (c * r) • dx f i (x + r • y) := by
  have haff : DifferentiableAt ℝ (fun z : Space => x + r • z) y :=
    (differentiableAt_const x).add (differentiableAt_id.const_smul r)
  have hcomp : DifferentiableAt ℝ (fun z => f (x + r • z)) y := hf.comp y haff
  rw [dx_const_smul c hcomp i, rescale_dx hf i, smul_smul]

/-- Parabolic rescaling preserves smooth Navier–Stokes `Solution`s. -/
theorem rescale_solution {u : Velocity} {p : Pressure} {Ω₀ : Set Space} {I₀ : Set ℝ}
    (hΩ₀ : IsOpen Ω₀) (hI₀ : IsOpen I₀) (sol : Solution u p Ω₀ I₀)
    (x : Space) (t r : ℝ) :
    Solution (rescaleVelocity x t r u) (rescalePressure x t r p)
      {y | x + r • y ∈ Ω₀} {s | t + r ^ 2 * s ∈ I₀} := by
  let Ω := {y : Space | x + r • y ∈ Ω₀}
  let I := {s : ℝ | t + r ^ 2 * s ∈ I₀}
  have hΩ_open : IsOpen Ω := hΩ₀.preimage (continuous_const.add (continuous_id.const_smul r))
  have hI_open : IsOpen I := hI₀.preimage (continuous_const.add (continuous_const.mul continuous_id))
  let Φ : ℝ × Space → ℝ × Space := fun q => (t + r ^ 2 * q.1, x + r • q.2)
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_const.add (contDiff_const.mul contDiff_fst)
    · exact contDiff_const.add (contDiff_snd.const_smul r)
  have hΦ_maps : MapsTo Φ (I ×ˢ Ω) (I₀ ×ˢ Ω₀) := fun ⟨s, y⟩ ⟨hs, hy⟩ => ⟨hs, hy⟩
  refine
    { velocity := ?_
      pressure := ?_
      solenoidal := ?_
      momentum := ?_ }
  · have hcomp : ContDiffOn ℝ ∞ ((Function.uncurry u) ∘ Φ) (I ×ˢ Ω) :=
      sol.velocity.comp hΦ_smooth.contDiffOn hΦ_maps
    exact hcomp.const_smul r
  · have hcomp : ContDiffOn ℝ ∞ ((Function.uncurry p) ∘ Φ) (I ×ˢ Ω) :=
      sol.pressure.comp hΦ_smooth.contDiffOn hΦ_maps
    exact hcomp.const_smul (r ^ 2)
  · intro s hs y hy
    have hu_at : ContDiffAt ℝ ∞ (u (t + r ^ 2 * s)) (x + r • y) :=
      smooth_slice_contDiffAt hΩ₀ hI₀ sol.velocity hs hy
    have hdx : ∀ i : Fin 3,
        dx (rescaleVelocity x t r u s) i y =
          (r ^ 2) • dx (u (t + r ^ 2 * s)) i (x + r • y) := by
      intro i
      change dx (fun z => r • u (t + r ^ 2 * s) (x + r • z)) i y = _
      rw [rescale_smul_dx r r (hu_at.differentiableAt (by simp)) i, sq]
    simp only [divV, hdx, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hdiv0 : divV (u (t + r ^ 2 * s)) (x + r • y) = 0 := sol.solenoidal _ hs _ hy
    change r ^ 2 * divV (u (t + r ^ 2 * s)) (x + r • y) = 0
    rw [hdiv0, mul_zero]
  · intro s hs y hy
    rw [hI_open.interior_eq] at hs
    have hs₀ : t + r ^ 2 * s ∈ interior I₀ := by rwa [hI₀.interior_eq]
    have hu_full : ContDiffAt ℝ ∞ (Function.uncurry u) (t + r ^ 2 * s, x + r • y) :=
      smooth_contDiffAt hΩ₀ hI₀ sol.velocity hs hy
    have hu_at : ContDiffAt ℝ ∞ (u (t + r ^ 2 * s)) (x + r • y) :=
      smooth_slice_contDiffAt hΩ₀ hI₀ sol.velocity hs hy
    have hp_at : ContDiffAt ℝ ∞ (p (t + r ^ 2 * s)) (x + r • y) :=
      smooth_slice_contDiffAt hΩ₀ hI₀ sol.pressure hs hy
    -- Time derivative: `r³ • ∂_t u`
    have htime_inner : HasDerivAt (fun σ : ℝ => t + r ^ 2 * σ) (r ^ 2) s := by
      simpa using (hasDerivAt_id' s).const_mul (r ^ 2) |>.const_add t
    have hu_time_diff : DifferentiableAt ℝ (fun τ => u τ (x + r • y)) (t + r ^ 2 * s) :=
      ((hu_full.comp (t + r ^ 2 * s) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
        (by simp))
    have htime : deriv (fun σ => rescaleVelocity x t r u σ y) s =
        (r ^ 3) • deriv (fun τ => u τ (x + r • y)) (t + r ^ 2 * s) := by
      have hc1 : HasDerivAt ((fun τ => u τ (x + r • y)) ∘ fun σ : ℝ => t + r ^ 2 * σ)
          (r ^ 2 • deriv (fun τ => u τ (x + r • y)) (t + r ^ 2 * s)) s :=
        hu_time_diff.hasDerivAt.scomp s htime_inner
      change HasDerivAt (fun σ => u (t + r ^ 2 * σ) (x + r • y))
        (r ^ 2 • deriv (fun τ => u τ (x + r • y)) (t + r ^ 2 * s)) s at hc1
      have hc2 : HasDerivAt (fun σ => r • u (t + r ^ 2 * σ) (x + r • y))
          (r • (r ^ 2 • deriv (fun τ => u τ (x + r • y)) (t + r ^ 2 * s))) s :=
        hc1.const_smul r
      change deriv (fun σ => r • u (t + r ^ 2 * σ) (x + r • y)) s = _
      rw [hc2.deriv, smul_smul]
      congr 1
      ring
    -- Convective derivative: `r³ • (u · ∇) u`
    have hconv : fderiv ℝ (rescaleVelocity x t r u s) y (rescaleVelocity x t r u s y) =
        (r ^ 3) • fderiv ℝ (u (t + r ^ 2 * s)) (x + r • y)
          (u (t + r ^ 2 * s) (x + r • y)) := by
      rw [fderiv_apply_eq_sum_dx, fderiv_apply_eq_sum_dx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdx_i : dx (rescaleVelocity x t r u s) i y =
          (r ^ 2) • dx (u (t + r ^ 2 * s)) i (x + r • y) := by
        change dx (fun z => r • u (t + r ^ 2 * s) (x + r • z)) i y = _
        rw [rescale_smul_dx r r (hu_at.differentiableAt (by simp)) i, sq]
      rw [hdx_i]
      dsimp [rescaleVelocity]
      rw [smul_smul,smul_smul]
      congr 1
      change (r * u (t + r ^ 2 * s) (x + r • y) i) * r ^ 2 =
        r ^ 3 * u (t + r ^ 2 * s) (x + r • y) i
      ring
    -- Laplacian: `r³ • Δ u`
    have hlap : lap (rescaleVelocity x t r u s) y =
        (r ^ 3) • lap (u (t + r ^ 2 * s)) (x + r • y) := by
      simp only [lap, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : dx (rescaleVelocity x t r u s) i =ᶠ[𝓝 y]
          fun z => (r ^ 2) • dx (u (t + r ^ 2 * s)) i (x + r • z) := by
        have hu2 : ContDiffAt ℝ 2 (u (t + r ^ 2 * s)) (x + r • y) := hu_at.of_le (by simp)
        have hev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (u (t + r ^ 2 * s)) (x + r • z) := by
          have hcont : ContinuousAt (fun z : Space => x + r • z) y :=
            continuousAt_const.add (continuousAt_id.const_smul r)
          exact hcont.tendsto.eventually
            ((hu2.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num))
        filter_upwards [hev] with z hz
        change dx (fun w => r • u (t + r ^ 2 * s) (x + r • w)) i z = _
        rw [rescale_smul_dx r r hz i, sq]
      have hdx_diff : DifferentiableAt ℝ (dx (u (t + r ^ 2 * s)) i) (x + r • y) :=
        differentiableAt_dx_of_contDiffAt2 (hu_at.of_le (by simp)) i
      rw [dx_congr_nhds h1 i, rescale_smul_dx (r ^ 2) r hdx_diff i]
      congr 1
    -- Pressure gradient: `r³ • ∇ p`
    have hgrad : grad (rescalePressure x t r p s) y =
        (r ^ 3) • grad (p (t + r ^ 2 * s)) (x + r • y) := by
      ext i
      have hp_diff : DifferentiableAt ℝ (p (t + r ^ 2 * s)) (x + r • y) :=
        hp_at.differentiableAt (by simp)
      change dx (fun z => (r ^ 2) • p (t + r ^ 2 * s) (x + r • z)) i y =
        r ^ 3 * dx (p (t + r ^ 2 * s)) i (x + r • y)
      rw [rescale_smul_dx (r ^ 2) r hp_diff i]
      simp only [smul_eq_mul]
      ring
    rw [htime, hconv, hlap, hgrad, ← smul_add, ← smul_sub, sol.momentum _ hs₀ _ hy]

/-- Scale invariance of the `L^3` cube mass under parabolic rescaling. -/
theorem rescale_cubeMass (u : Velocity) (x : Space) (t s r ρ : ℝ) (hr : 0 < r) :
    cubeMass (rescaleVelocity x t r u s) (ball 0 ρ) =
      cubeMass (u (t + r ^ 2 * s)) (ball x (r * ρ)) := by
  have hfin : Module.finrank ℝ Space = 3 := by simp
  dsimp [cubeMass, rescaleVelocity]
  have hnorm : ∀ y : Space,
      ‖r • u (t + r ^ 2 * s) (x + r • y)‖ ^ 3 =
        r ^ 3 * ‖u (t + r ^ 2 * s) (x + r • y)‖ ^ 3 := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow]
  simp_rw [hnorm, MeasureTheory.integral_const_mul]
  let g : Space → ℝ := fun z => ‖u (t + r ^ 2 * s) (x + z)‖ ^ 3
  change r ^ 3 * ∫ y in ball (0 : Space) ρ, g (r • y) =
    ∫ z in ball x (r * ρ), ‖u (t + r ^ 2 * s) z‖ ^ 3
  rw [Measure.setIntegral_comp_smul volume g (ball (0 : Space) ρ) hr.ne', hfin]
  have habs : |((r ^ 3)⁻¹)| = (r ^ 3)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hr 3))
  have hball : r • ball (0 : Space) ρ = ball (0 : Space) (r * ρ) := by
    rcases lt_or_ge 0 ρ with hρ | hρ
    · ext z
      simp only [Set.mem_smul_set, mem_ball, dist_zero_right]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_lt_mul_of_pos_left hy hr
      · intro hz
        refine ⟨r⁻¹ • z, ?_, smul_inv_smul₀ hr.ne' z⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
          inv_mul_lt_iff₀ hr]
        exact hz
    · have h1 : ball (0 : Space) ρ = ∅ := ball_eq_empty.2 hρ
      have h2 : ball (0 : Space) (r * ρ) = ∅ :=
        ball_eq_empty.2 (mul_nonpos_of_nonneg_of_nonpos hr.le hρ)
      simp [h1, h2]
  rw [habs, hball, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hr.ne'), one_mul]
  have htrans : (fun z : Space => x + z) ⁻¹' ball x (r * ρ) = ball (0 : Space) (r * ρ) := by
    ext z
    simp [mem_ball, dist_eq_norm]
  have hmp : MeasurePreserving (fun z : Space => x + z) volume volume :=
    measurePreserving_add_left volume x
  have hemb : MeasurableEmbedding (fun z : Space => x + z) :=
    (Homeomorph.addLeft x).measurableEmbedding
  simpa [g, htrans] using
    (hmp.setIntegral_preimage_emb hemb (fun w => ‖u (t + r ^ 2 * s) w‖ ^ 3) (ball x (r * ρ)))

/-- Rescaling `(u, p)` from `B_4 × [-4, 0]` at `(x, t) ∈ B_1 × [-1, 0]` with `r = 1 / R`, `R ≥ 1`,
yields `critical U (ball 0 (2 * R)) (Icc (-1) 0) A`. -/
theorem rescale_critical {u : Velocity} {A : ℝ}
    (hcrit : critical u (ball 0 4) (Icc (-4) 0) A)
    {x : Space} {t R : ℝ} (hx : x ∈ ball 0 1) (ht : t ∈ Icc (-1) 0) (hR : 1 ≤ R) :
    critical (rescaleVelocity x t (1 / R) u) (ball 0 (2 * R)) (Icc (-1) 0) A := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hr_pos : 0 < (1 / R : ℝ) := one_div_pos.2 hR_pos
  intro s hs
  have hr2_le : (1 / R : ℝ) ^ 2 ≤ 1 := by
    have hr_le : (1 / R : ℝ) ≤ 1 := div_le_one_of_le₀ hR hR_pos.le
    nlinarith [hr_pos.le]
  have hts : t + (1 / R) ^ 2 * s ∈ Icc (-4) 0 := by
    rcases ht with ⟨ht1, ht2⟩
    rcases hs with ⟨hs1, hs2⟩
    constructor <;> nlinarith
  have hball_sub : ball x ((1 / R) * (2 * R)) ⊆ ball (0 : Space) 4 := by
    have hrad : (1 / R) * (2 * R) = 2 := by field_simp [hR_pos.ne']
    rw [hrad]
    intro z hz
    rw [mem_ball, dist_zero_right] at hx ⊢
    rw [mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - x) x
    linarith
  obtain ⟨hint₀, hmass₀⟩ := hcrit (t + (1 / R) ^ 2 * s) hts
  have hint_sub : IntegrableOn (fun w => ‖u (t + (1 / R) ^ 2 * s) w‖ ^ 3)
      (ball x ((1 / R) * (2 * R))) volume :=
    hint₀.mono_set hball_sub
  have haff_mp : MeasurePreserving (fun z : Space => x + z) volume volume :=
    measurePreserving_add_left volume x
  have haff_emb : MeasurableEmbedding (fun z : Space => x + z) :=
    (Homeomorph.addLeft x).measurableEmbedding
  have hpre1 : (fun z : Space => x + z) ⁻¹' ball x ((1 / R) * (2 * R)) =
      ball (0 : Space) ((1 / R) * (2 * R)) := by
    ext z; simp [mem_ball, dist_eq_norm]
  have hint1 : IntegrableOn (fun z => ‖u (t + (1 / R) ^ 2 * s) (x + z)‖ ^ 3)
      (ball (0 : Space) ((1 / R) * (2 * R))) volume := by
    rw [← hpre1]
    exact (haff_mp.integrableOn_comp_preimage haff_emb).2 hint_sub
  have hpre2 : (fun y : Space => (1 / R : ℝ) • y) ⁻¹' ball (0 : Space) ((1 / R) * (2 * R)) =
      ball (0 : Space) (2 * R) := by
    ext y
    simp only [Set.mem_preimage, mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg hr_pos.le]
    exact mul_lt_mul_iff_right₀ hr_pos
  have hint2 : IntegrableOn (fun y => ‖u (t + (1 / R) ^ 2 * s) (x + (1 / R : ℝ) • y)‖ ^ 3)
      (ball (0 : Space) (2 * R)) volume := by
    rw [← integrable_indicator_iff measurableSet_ball] at hint1 ⊢
    have hcomp := hint1.comp_smul hr_pos.ne'
    have hind : (fun y => (ball (0 : Space) ((1 / R) * (2 * R))).indicator
        (fun z => ‖u (t + (1 / R) ^ 2 * s) (x + z)‖ ^ 3) ((1 / R : ℝ) • y)) =
        (ball (0 : Space) (2 * R)).indicator
          (fun y => ‖u (t + (1 / R) ^ 2 * s) (x + (1 / R : ℝ) • y)‖ ^ 3) := by
      ext y
      by_cases hy : y ∈ ball (0 : Space) (2 * R)
      · have hy' : (1 / R : ℝ) • y ∈ ball (0 : Space) ((1 / R) * (2 * R)) := by
          rw [← hpre2] at hy; exact hy
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
      · have hy' : (1 / R : ℝ) • y ∉ ball (0 : Space) ((1 / R) * (2 * R)) := by
          rw [← hpre2] at hy; exact hy
        rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
    rwa [← hind]
  refine ⟨?_, ?_⟩
  · have hscale : (fun y => ‖rescaleVelocity x t (1 / R) u s y‖ ^ 3) =
        fun y => (1 / R) ^ 3 * ‖u (t + (1 / R) ^ 2 * s) (x + (1 / R : ℝ) • y)‖ ^ 3 := by
      ext y
      dsimp [rescaleVelocity]
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
    rw [hscale]
    exact Integrable.const_mul hint2 _
  · rw [rescale_cubeMass u x t s (1 / R) (2 * R) hr_pos]
    have hmono : cubeMass (u (t + (1 / R) ^ 2 * s)) (ball x ((1 / R) * (2 * R))) ≤
        cubeMass (u (t + (1 / R) ^ 2 * s)) (ball 0 4) := by
      refine setIntegral_mono_set hint₀ (Eventually.of_forall fun z => by positivity) ?_
      exact Eventually.of_forall hball_sub
    exact hmono.trans hmass₀

/-- Divergence of the Laplacian of a smooth solenoidal field vanishes. -/
lemma divV_lap_eq_zero_of_solenoidal {v : Space → Space} {Ω : Set Space}
    (hΩ : IsOpen Ω) (hv : ∀ z ∈ Ω, ContDiffAt ℝ ∞ v z) (hsol : ∀ z ∈ Ω, divV v z = 0)
    {y : Space} (hy : y ∈ Ω) :
    divV (lap v) y = 0 := by
  have hv_coord : ∀ z ∈ Ω, ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun w => v w i) z :=
    fun z hz i => (contDiffAt_piLp 2).1 (hv z hz) i
  have hlap_coord : ∀ z ∈ Ω, ∀ i : Fin 3, lap v z i = lap (fun w => v w i) z := by
    intro z hz i
    have hvz2 : ContDiffAt ℝ 2 v z := (hv z hz).of_le (by simp)
    rw [lap, space_sum_apply]
    simp only [lap]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (fun w => dx v j w i) =ᶠ[𝓝 z] dx (fun w => v w i) j := by
      filter_upwards [hvz2.eventually (by simp)] with w hw
      exact dx_space_coord (hw.differentiableAt (by norm_num)) j i
    have hdj : DifferentiableAt ℝ (dx v j) z :=
      differentiableAt_dx_of_contDiffAt2 hvz2 j
    rw [dx_space_coord hdj j i, dx_congr_nhds h1 j]
  have hdiv_eq : divV (lap v) y = lap (divV v) y := by
    simp only [divV, lap]
    calc
      ∑ i : Fin 3, dx (fun z => ∑ j : Fin 3, dx (dx v j) j z) i y i
          = ∑ i : Fin 3, dx (fun z => (∑ j : Fin 3, dx (dx v j) j z) i) i y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hdiff_sum : DifferentiableAt ℝ (fun z => ∑ j : Fin 3, dx (dx v j) j z) y := by
              refine DifferentiableAt.fun_sum fun j _ => ?_
              have h1 : ContDiffAt ℝ ∞ (dx v j) y := by
                let L : (Space →L[ℝ] Space) →L[ℝ] Space :=
                  ContinuousLinearMap.apply ℝ Space (direction j)
                exact L.contDiff.contDiffAt.comp y ((hv y hy).fderiv_right (m := ∞) (by simp))
              exact differentiableAt_dx_of_contDiffAt2 (h1.of_le (by simp)) j
            exact dx_space_coord hdiff_sum i i
      _ = ∑ i : Fin 3, dx (fun z => ∑ j : Fin 3, dx (dx (fun w => v w i) j) j z) i y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hev : (fun z => (∑ j : Fin 3, dx (dx v j) j z) i) =ᶠ[𝓝 y]
                fun z => ∑ j : Fin 3, dx (dx (fun w => v w i) j) j z := by
              filter_upwards [hΩ.mem_nhds hy] with z hz
              exact hlap_coord z hz i
            exact dx_congr_nhds hev i
      _ = ∑ i : Fin 3, ∑ j : Fin 3, dx (dx (dx (fun w => v w i) j) j) i y := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine dx_finset_sum Finset.univ (fun j _ => ?_) i
            have hvi := hv_coord y hy i
            have h1 : ContDiffAt ℝ ∞ (dx (fun w => v w i) j) y :=
              ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffAt.comp y
                (hvi.fderiv_right (m := ∞) (by simp)))
            have h2 : ContDiffAt ℝ ∞ (dx (dx (fun w => v w i) j) j) y :=
              ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffAt.comp y
                (h1.fderiv_right (m := ∞) (by simp)))
            exact h2.differentiableAt (by simp)
      _ = ∑ j : Fin 3, ∑ i : Fin 3, dx (dx (dx (fun w => v w i) i) j) j y := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hvi := hv_coord y hy i
            have h_j : ContDiffAt ℝ ∞ (dx (fun w => v w i) j) y :=
              ((ContinuousLinearMap.apply ℝ ℝ (direction j)).contDiff.contDiffAt.comp y
                (hvi.fderiv_right (m := ∞) (by simp)))
            rw [dx_comm (h_j.of_le (by simp)) i j]
            have hev : dx (dx (fun w => v w i) j) i =ᶠ[𝓝 y] dx (dx (fun w => v w i) i) j := by
              filter_upwards [hΩ.mem_nhds hy] with z hz
              exact dx_comm ((hv_coord z hz i).of_le (by simp)) i j
            exact dx_congr_nhds hev j
      _ = ∑ j : Fin 3, dx (dx (fun w => ∑ i : Fin 3, dx v i w i) j) j y := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsum1 : dx (fun w => ∑ i : Fin 3, dx v i w i) j =ᶠ[𝓝 y]
                fun z => ∑ i : Fin 3, dx (dx (fun w => v w i) i) j z := by
              filter_upwards [hΩ.mem_nhds hy] with z hz
              have hcoord : (fun w => ∑ i : Fin 3, dx v i w i) =ᶠ[𝓝 z]
                  fun w => ∑ i : Fin 3, dx (fun x => v x i) i w := by
                filter_upwards [hΩ.mem_nhds hz] with w hw
                refine Finset.sum_congr rfl fun i _ =>
                  dx_space_coord ((hv w hw).differentiableAt (by simp)) i i
              rw [dx_congr_nhds hcoord j]
              refine dx_finset_sum Finset.univ (fun i _ => ?_) j
              exact differentiableAt_dx_of_contDiffAt2 ((hv_coord z hz i).of_le (by simp)) i
            rw [dx_congr_nhds hsum1 j]
            refine (dx_finset_sum Finset.univ (fun i _ => ?_) j).symm
            have hvi := hv_coord y hy i
            have h1 : ContDiffAt ℝ ∞ (dx (fun w => v w i) i) y :=
              ((ContinuousLinearMap.apply ℝ ℝ (direction i)).contDiff.contDiffAt.comp y
                (hvi.fderiv_right (m := ∞) (by simp)))
            exact differentiableAt_dx_of_contDiffAt2 (h1.of_le (by simp)) j
  rw [hdiv_eq]
  have hzero : divV v =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz using hsol z hz
  rw [lap_congr_nhds hzero, lap_zero]

/-- Divergence of the time derivative of a smooth solenoidal velocity vanishes. -/
lemma divV_deriv_eq_zero_of_solenoidal {U : Velocity} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (hU : smooth U Ω I)
    (hsol : ∀ t ∈ I, ∀ x ∈ Ω, divV (U t) x = 0)
    {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ Ω) :
    divV (fun z => deriv (fun σ => U σ z) s) y = 0 := by
  have hdiff_dt : DifferentiableAt ℝ (fun z => deriv (fun σ => U σ z) s) y := by
    let L : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
      ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))
    have hUat := smooth_contDiffAt hΩ hI hU hs hy
    have hL : ContDiffAt ℝ ∞ (fun z : Space => L (fderiv ℝ (Function.uncurry U) (s, z))) y :=
      L.contDiff.contDiffAt.comp y
        ((hUat.fderiv_right (m := ∞) (by simp)).comp y (contDiffAt_const.prodMk contDiffAt_id))
    have hev : (fun z => deriv (fun σ => U σ z) s) =ᶠ[𝓝 y]
        fun z => L (fderiv ℝ (Function.uncurry U) (s, z)) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact uncurry_deriv_eq ((smooth_contDiffAt hΩ hI hU hs hz).differentiableAt (by simp))
    exact (hL.differentiableAt (by simp)).congr_of_eventuallyEq hev
  have hsum : divV (fun z => deriv (fun σ => U σ z) s) y =
      ∑ i : Fin 3, deriv (fun σ => dx (U σ) i y i) s := by
    simp only [divV]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dx_space_coord hdiff_dt i i]
    have hUi : ContDiffAt ℝ ∞ (Function.uncurry (fun σ z => U σ z i)) (s, y) :=
      smooth_contDiffAt hΩ hI (smooth_coord hU i) hs hy
    have hcomm := deriv_dx_comm (hUi.of_le (by simp)) i
    have hev1 : (fun z => (deriv (fun σ => U σ z) s) i) =ᶠ[𝓝 y]
        fun z => deriv (fun σ => U σ z i) s := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      have hdiff_s : DifferentiableAt ℝ (fun σ => U σ z) s :=
        ((smooth_contDiffAt hΩ hI hU hs hz).comp s
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      let Pi_proj : Space →L[ℝ] ℝ := EuclideanSpace.proj i
      have hc : HasDerivAt (Pi_proj ∘ fun σ => U σ z)
          (Pi_proj (deriv (fun σ => U σ z) s)) s :=
        Pi_proj.hasFDerivAt.comp_hasDerivAt s hdiff_s.hasDerivAt
      change HasDerivAt (fun σ => U σ z i) ((deriv (fun σ => U σ z) s) i) s at hc
      exact hc.deriv.symm
    have hev2 : (fun σ => dx (fun z => U σ z i) i y) =ᶠ[𝓝 s]
        fun σ => dx (U σ) i y i := by
      filter_upwards [hI.mem_nhds hs] with σ hσ
      exact (dx_space_coord
        ((smooth_slice_contDiffAt hΩ hI hU hσ hy).differentiableAt (by simp)) i i).symm
    rw [dx_congr_nhds hev1 i, hcomm, hev2.deriv_eq]
  rw [hsum]
  have hdiff_i : ∀ i : Fin 3, DifferentiableAt ℝ (fun σ => dx (U σ) i y i) s := by
    intro i
    have hdx_smooth : smooth (fun σ z => dx (U σ) i z i) Ω I :=
      smooth_coord (smooth_dx hΩ hI hU i) i
    exact ((smooth_contDiffAt hΩ hI hdx_smooth hs hy).comp s
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hderiv_sum : ∑ i : Fin 3, deriv (fun σ => dx (U σ) i y i) s =
      deriv (fun σ => ∑ i : Fin 3, dx (U σ) i y i) s := by
    have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) => (hdiff_i i).hasDerivAt
    have hfun : (fun σ => ∑ i : Fin 3, dx (U σ) i y i) =
        ∑ i ∈ (Finset.univ : Finset (Fin 3)), fun σ => dx (U σ) i y i := by
      ext σ; simp
    rw [hfun, h.deriv]
  rw [hderiv_sum]
  have hzero : (fun σ => ∑ i : Fin 3, dx (U σ) i y i) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [hI.mem_nhds hs] with σ hσ using hsol σ hσ y hy
  rw [hzero.deriv_eq, deriv_const]

/-- Navier–Stokes pressure Poisson equation derived directly from `Solution`:
`Δ P(s, y) = - ∑ i, ∑ j, ∂_i ∂_j (U_i U_j)(s, y)` on `I × Ω`. -/
theorem solution_pressure_poisson {U : Velocity} {P : Pressure} {Ω : Set Space} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I) (sol : Solution U P Ω I)
    {s : ℝ} {y : Space} (hs : s ∈ I) (hy : y ∈ Ω) :
    lap (P s) y =
      -∑ i : Fin 3, ∑ j : Fin 3, dx (dx (fun z => U s z i * U s z j) j) i y := by
  have hs_int : s ∈ interior I := by rwa [hI.interior_eq]
  have hP_at : ContDiffAt ℝ ∞ (P s) y :=
    smooth_slice_contDiffAt hΩ hI sol.pressure hs hy
  rw [← divV_grad (hP_at.of_le (by simp))]
  have hgrad_eq : grad (P s) =ᶠ[𝓝 y]
      fun z => lap (U s) z - deriv (fun σ => U σ z) s - fderiv ℝ (U s) z (U s z) := by
    filter_upwards [hΩ.mem_nhds hy] with z hz
    have hm := sol.momentum s hs_int z hz
    ext i
    have hmi := congrArg (fun v : Space => v i) hm
    simp only [PiLp.add_apply, PiLp.sub_apply] at hmi ⊢
    linarith
  have hdiv_eq : grad (P s) =ᶠ[𝓝 y]
      fun z => (lap (U s) z - deriv (fun σ => U σ z) s) - divOuter (U s) (U s) z := by
    filter_upwards [hgrad_eq, hΩ.mem_nhds hy] with z hz hΩz
    have hUz : DifferentiableAt ℝ (U s) z :=
      (smooth_slice_contDiffAt hΩ hI sol.velocity hs hΩz).differentiableAt (by simp)
    rw [hz, divOuter_eq_fderiv hUz hUz (sol.solenoidal s hs z hΩz)]
  rw [divV_congr_nhds hdiv_eq]
  have hlap_diff : DifferentiableAt ℝ (lap (U s)) y := by
    have hlap_s : smooth (fun σ z => lap (U σ) z) Ω I := by
      unfold lap
      have : ∀ i : Fin 3, smooth (fun σ z => dx (dx (U σ) i) i z) Ω I := fun i =>
        smooth_dx hΩ hI (smooth_dx hΩ hI sol.velocity i) i
      intro p hp
      exact ContDiffWithinAt.sum fun i _ => this i p hp
    exact (smooth_slice_contDiffAt hΩ hI hlap_s hs hy).differentiableAt (by simp)
  have hdt_diff : DifferentiableAt ℝ (fun z => deriv (fun σ => U σ z) s) y := by
    let L : (ℝ × Space →L[ℝ] Space) →L[ℝ] Space :=
      ContinuousLinearMap.apply ℝ Space ((1 : ℝ), (0 : Space))
    have hUat := smooth_contDiffAt hΩ hI sol.velocity hs hy
    have hL : ContDiffAt ℝ ∞ (fun z : Space => L (fderiv ℝ (Function.uncurry U) (s, z))) y :=
      L.contDiff.contDiffAt.comp y
        ((hUat.fderiv_right (m := ∞) (by simp)).comp y (contDiffAt_const.prodMk contDiffAt_id))
    have hev : (fun z => deriv (fun σ => U σ z) s) =ᶠ[𝓝 y]
        fun z => L (fderiv ℝ (Function.uncurry U) (s, z)) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact uncurry_deriv_eq ((smooth_contDiffAt hΩ hI sol.velocity hs hz).differentiableAt (by simp))
    exact (hL.differentiableAt (by simp)).congr_of_eventuallyEq hev
  have houter_coord_diff : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun z => ∑ j : Fin 3, dx (fun w => U s w j * U s w i) j z) y := by
    intro i
    refine DifferentiableAt.fun_sum fun j _ => ?_
    have hprod_smooth : smooth (fun σ w => U σ w j * U σ w i) Ω I :=
      smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i)
    have hdx_s : smooth (fun σ z => dx (fun w => U σ w j * U σ w i) j z) Ω I :=
      smooth_dx hΩ hI hprod_smooth j
    exact (smooth_slice_contDiffAt hΩ hI hdx_s hs hy).differentiableAt (by simp)
  have houter_diff : DifferentiableAt ℝ (divOuter (U s) (U s)) y :=
    differentiableAt_toLp houter_coord_diff
  have hsub_diff : DifferentiableAt ℝ (fun z => lap (U s) z - deriv (fun σ => U σ z) s) y :=
    hlap_diff.sub hdt_diff
  rw [divV_sub hsub_diff houter_diff, divV_sub hlap_diff hdt_diff]
  have hdiv_lap : divV (lap (U s)) y = 0 :=
    divV_lap_eq_zero_of_solenoidal hΩ
      (fun z hz => smooth_slice_contDiffAt hΩ hI sol.velocity hs hz)
      (fun z hz => sol.solenoidal s hs z hz) hy
  have hdiv_dt : divV (fun z => deriv (fun σ => U σ z) s) y = 0 :=
    divV_deriv_eq_zero_of_solenoidal hΩ hI sol.velocity sol.solenoidal hs hy
  rw [hdiv_lap, hdiv_dt, sub_zero, zero_sub]
  congr 1
  simp only [divV]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdo : divOuter (U s) (U s) =
      fun z => WithLp.toLp 2 (fun k => ∑ j : Fin 3, dx (fun w => U s w j * U s w k) j z) := rfl
  rw [hdo, dx_toLp houter_coord_diff i]
  change dx (fun z => ∑ j : Fin 3, dx (fun w => U s w j * U s w i) j z) i y =
    ∑ j : Fin 3, dx (dx (fun z => U s z i * U s z j) j) i y
  rw [dx_finset_sum Finset.univ (fun j _ => by
    have hprod_smooth : smooth (fun σ w => U σ w j * U σ w i) Ω I :=
      smooth_mul (smooth_coord sol.velocity j) (smooth_coord sol.velocity i)
    exact (smooth_slice_contDiffAt hΩ hI (smooth_dx hΩ hI hprod_smooth j) hs hy).differentiableAt
      (by simp)) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomm_mul : (fun w => U s w j * U s w i) = fun w => U s w i * U s w j := by
    ext w; ring
  rw [hcomm_mul]


end CriticalFlow.PressureAnalysis
