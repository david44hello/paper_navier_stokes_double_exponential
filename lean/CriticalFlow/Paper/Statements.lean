-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Consequences

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


/-- Proposition 2.1, including the alternative mild splitting. -/
theorem proposition_2_1 (G : Regular.GlobalInputs) : EpochTheorem :=
  Regular.global_epoch G

/-- Estimate (2.9) for a whole-space source interval. -/
theorem transfer_estimate (tao : Tao43) (ext : SmoothExtension) (law : VorticityEquation) :
    Transfer := transfer tao ext law

/-- Lemma 3.1, for a smooth field on the closed box. -/
theorem lemma_3_1 (tao : Tao41) (cut : SmoothCutoffs) (ext : SmoothExtension) :
    SlabEstimate := slab_estimate tao cut ext

/-- Proposition 4.1, Corollaries 4.2 and 5.3 and Proposition 7.1.
For each sufficiently small positive speed threshold, the velocity tail threshold
is common to all four assertions. Inputs are the global and counting
estimates, local and weak compactness, energy, weak testing and density.
The classical flows are on [−1,0] for Proposition 4.1 and on [0,T) with T > 0
for the other assertions. The density bound is near a singular point. -/
theorem concentration_and_count (G : Regular.GlobalInputs) (S : Counting.CountInputs)
    (compact : LocalCompactness) (en : EnergyInequality) (bal : WeakBalance)
    (density : HelmholtzDensity) (weak : WeakCompactness) :
    ∃ m : ℝ, 0 < m ∧ ∀ μ : ℝ, 0 < μ → μ ≤ m →
      ∃ a : ℝ, 0 < a ∧ AnnularConcentration a μ ∧ Persistence a ∧ SingularCount a ∧
        ∀ L η : ℝ, 0 ≤ L → 0 < η → ∃ c : ℝ, 0 < c ∧
        ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico 0 T) →
        ∀ x ∈ singularSet u T, ∀ r₀ : ℝ, 0 < r₀ → r₀ < Real.sqrt T →
        lowerDensity (tail u T a) r₀ L η → ∀ B ∈ 𝓝 x,
        ∀ᶠ t in 𝓝[<] T, c * Real.log ((T-t)⁻¹) ≤ cubeMass (u t) B := by
  obtain ⟨m,hm,H⟩ := joint_at_small_thresholds (Regular.global_epoch G) (Counting.shell_theorem S)
    G.tao G.gaussian S.regularity G.extension G.cutoffs G.vorticity_law G.scaled
    compact en bal density weak
  refine ⟨m,hm,?_⟩
  intro μ hμ hμ'
  obtain ⟨a,ha,ann,pers,dens,count⟩ := H μ hμ hμ'
  exact ⟨a,ha,ann,pers,count,fun _ _ hl hη => density_neighborhood dens hl hη⟩

/-- Theorem 5.1 for smooth whole-space classical flow on [0,T], T positive, with
uniform spatial L³ bound A ≥ 2, for all derivative orders, given GlobalInputs. -/
theorem theorem_5_1 (G : Regular.GlobalInputs) : GlobalBound :=
  Regular.global_bound G

/-- Corollary 5.2, a limit superior for classical flow on [0,T) at finite breakdown
T > 0, given GlobalInputs, bounded mild well-posedness and bounded classical continuation. -/
theorem corollary_5_2 (G : Regular.GlobalInputs) (m : BoundedMildWellPosed)
    (cont : BoundedClassicalContinuation) : GlobalOrlicz :=
  globalOrlicz_of_globalBound m cont (theorem_5_1 G)

/-- Theorem 6.1 for a smooth solution on a neighborhood of the closed larger
cylinder at scale r > 0 with spatial L³ norm at most A ≥ 2 on B(x,4r) from
t−4r² to t. No prescribed pressure bound is used. Assumes LocalInputs. -/
theorem theorem_6_1 (G : Inside.LocalInputs) : LocalBound :=
  Inside.interior_bound G

/-- Corollary 6.2 for smooth locally suitable flows on Ω × (T−τ,T), Ω open, τ positive,
with local energy and dissipation bounds and L^(3/2) pressure through T
on each smaller cylinder. Assumes LocalInputs, double Riesz estimates and
the harmonic interior estimate. -/
theorem corollary_6_2 (G : Inside.LocalInputs) (cz : OrliczLocal.CalderonZygmundRiesz)
    (harm : OrliczLocal.HarmonicInteriorEstimate) : LocalOrlicz :=
  Inside.interior_blowup G cz harm

/-- Proposition 7.1 and the earlier energy charge at every singular point,
given CountInputs, for every sufficiently small positive threshold.
For classical flow on [0,T), T > 0, the charge and cover use positive radii
strictly below the square root of T. -/
theorem proposition_7_1 (S : Counting.CountInputs) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → SingularCount a ∧ Charge a := by
  obtain ⟨a₀,ha₀,H⟩ := Counting.unit_charge S
  exact ⟨a₀,ha₀,fun a ha ha' => ⟨count_of_unit S.scaling ha (H _ ha ha'),
    charge_of_unit S.scaling (H _ ha ha')⟩⟩

/-- The weak L^p estimate following Proposition 7.1. -/
theorem count_from_weak_norm (S : Counting.CountInputs) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (q : Pressure),
      ClassicalFlow u q (Ico 0 T) → ∀ F : Finset Space, ↑F ⊆ singularSet u T →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal C *
          liminf (fun r => ENNReal.ofReal (r^(p-3))*weakPower (u (T-r^2)) p) (𝓝[>] 0) := by
  obtain ⟨a,ha,H⟩ := Counting.unit_charge S
  exact count_weak_power S.scaling ha (H a ha le_rfl) hp

/-- The quadratic gradient estimate following Proposition 7.1. -/
theorem count_from_gradient (S : Counting.CountInputs) (sob : Counting.SobolevSix)
    (en : EnergyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure),
      ClassicalFlow u p (Ico 0 T) → ∀ F : Finset Space, ↑F ⊆ singularSet u T →
        (F.card : ℝ≥0∞) ≤ ENNReal.ofReal C *
          liminf (fun r => ENNReal.ofReal (Counting.gradScale u T r)) (𝓝[>] 0) := by
  obtain ⟨a,ha,H⟩ := Counting.unit_charge S
  exact Counting.gradient_count sob en ha (charge_of_unit S.scaling (H a ha le_rfl))

/-- Appendix A, Lemma A.1 on the half cylinder up to and including its top. -/
theorem lemma_A_1 (background : Interior.InteriorInputs) : InteriorEstimate :=
  Interior.interior_estimate background

end CriticalFlow
