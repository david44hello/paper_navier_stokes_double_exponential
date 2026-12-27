-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
@[expose] public section
noncomputable section
/-! Velocity bounds and concentration for three-dimensional Navier–Stokes flow.
The comparison problems appear at the end. Their analytic inputs are explicit.
The library supplies the proofs under the same names. -/
namespace CriticalFlow
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Velocity := ℝ → Space → Space
abbrev Pressure := ℝ → Space → ℝ
def direction (i : Fin 3) : Space := EuclideanSpace.single i 1
def dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) (i : Fin 3) (x : Space) : E :=
  fderiv ℝ f x (direction i)
def lap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) (x : Space) : E :=
  ∑ i, dx (dx f i) i x
def divV (f : Space → Space) (x : Space) : ℝ := ∑ i, dx f i x i
def grad (p : Space → ℝ) (x : Space) : Space := WithLp.toLp 2 (fun i => dx p i x)
def curl (f : Space → Space) (x : Space) : Space :=
  !₂[dx f 1 x 2 - dx f 2 x 1, dx f 2 x 0 - dx f 0 x 2, dx f 0 x 1 - dx f 1 x 0]
def gradSq (f : Space → Space) (x : Space) : ℝ := ∑ i, ‖dx f i x‖ ^ 2
def jet (u : Velocity) (j : ℕ) (t : ℝ) (x : Space) : ℝ := ‖iteratedFDeriv ℝ j (u t) x‖
def smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → Space → E) (Ω : Set Space) (I : Set ℝ) : Prop := ContDiffOn ℝ ∞ (Function.uncurry v) (I ×ˢ Ω)
structure Solution (u : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ) : Prop where
  velocity : smooth u Ω I
  pressure : smooth p Ω I
  solenoidal : ∀ t ∈ I, ∀ x ∈ Ω, divV (u t) x = 0
  momentum : ∀ t ∈ interior I, ∀ x ∈ Ω,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) = lap (u t) x - grad (p t) x
def finiteEnergy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → Space → E) (I : Set ℝ) : Prop :=
  ∀ J : Set ℝ, IsCompact J → J ⊆ I → ∀ j : ℕ, ∃ B : ℝ≥0, ∀ t ∈ J, eLpNorm (fun x : Space =>
      iteratedFDerivWithin ℝ j (Function.uncurry v) (I ×ˢ univ) (t,x)) 2 volume ≤ B
structure ClassicalFlow (u : Velocity) (p : Pressure) (I : Set ℝ) : Prop extends Solution u p univ I where
  u_energy : finiteEnergy u I
  p_energy : finiteEnergy p I
def localFlow (u : Velocity) (p : Pressure) (x : Space) (t r : ℝ) : Prop :=
  ∃ U : Set Space, ∃ I : Set ℝ, IsOpen U ∧ IsOpen I ∧ closedBall x (4*r) ⊆ U ∧
    Icc (t-4*r^2) t ⊆ I ∧ Solution u p U I
def cubeMass (v : Space → Space) (S : Set Space) : ℝ := ∫ x in S, ‖v x‖ ^ 3
def energy (v : Space → Space) (S : Set Space) : ℝ := ∫ x in S, ‖v x‖ ^ 2
def critical (u : Velocity) (Ω : Set Space) (I : Set ℝ) (A : ℝ) : Prop :=
  ∀ t ∈ I, IntegrableOn (fun x => ‖u t x‖ ^ 3) Ω volume ∧ cubeMass (u t) Ω ≤ A^3
def annulus (x : Space) (r R : ℝ) : Set Space := {y | r < dist y x ∧ dist y x < R}
def tailEnergy (v : Space → Space) (a : ℝ) : ℝ := energy v {x | a < ‖v x‖}
def tail (u : Velocity) (T a r : ℝ) : ℝ := tailEnergy (u (T-r^2)) (a/(2*r)) / r
def weakCube (v : Space → Space) : ℝ≥0∞ := ⨆ s : ℝ, ⨆ _ : 0 < s, ENNReal.ofReal (s^3) * volume {x | s < ‖v x‖}
def singular (u : Velocity) (Ω : Set Space) (I : Set ℝ) (T : ℝ) (x : Space) : Prop :=
  x ∈ Ω ∧ ∀ r : ℝ, 0 < r → ∀ B : ℝ, ∃ t ∈ I ∩ Ioo (T-r^2) T, ∃ y ∈ Ω ∩ ball x r, B < ‖u t y‖
def singularSet (u : Velocity) (T : ℝ) : Set Space := {x | singular u univ (Ico 0 T) T x}
def weakTrace (u : Velocity) (T : ℝ) (v : Space → Space) : Prop :=
  MemLp v 2 volume ∧ ∀ φ : Space → Space, MemLp φ 2 volume →
    Tendsto (fun s => ∫ x, inner ℝ (u s x) (φ x)) (𝓝[<] T) (𝓝 (∫ x, inner ℝ (v x) (φ x)))
def doubleExp (C A : ℝ) : ℝ := Real.exp (Real.exp (C * A ^ C))
def slowLog (s : ℝ) : ℝ := Real.log (Real.log (Real.exp (Real.exp 1) + s))
def orliczBlowup (u : Velocity) (S : Set Space) (T θ β : ℝ) : Prop := ∀ M δ : ℝ, 0 < δ → ∃ t ∈ Ioo (T-δ) T,
    ENNReal.ofReal (M * slowLog ((T-t)⁻¹) ^ β) < ∫⁻ x in S, ENNReal.ofReal (‖u t x‖^3 / slowLog ‖u t x‖ ^ θ)
def InteriorEstimate : Prop := ∀ (A : ℝ), 0 < A → ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (x : Space) (t r : ℝ), 0 < r → ∀ (u : Velocity) (p : Pressure), Solution u p (ball x r) (Ioc (t-r^2) t) →
    (∀ s ∈ Ioc (t-r^2) t, ∀ y ∈ ball x r, ‖u s y‖ ≤ A / r) →
    ∀ s ∈ Ioc (t-(r/2)^2) t, ∀ y ∈ ball x (r/2), jet u j s y ≤ C / r^(j+1)
def AnnularConcentration (a μ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 2 ≤ M → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Icc (-1) 0) → tailEnergy (u (-1)) a ≤ M → μ < ‖u 0 0‖ →
    let K := M^C
    ∃ E : Set Space, IsCompact E ∧ E ⊆ annulus 0 1 K ∧ (∀ x ∈ E, ‖u 0 x‖ + Real.sqrt (gradSq (u 0) x) ≤ K) ∧
      Real.exp (-K) ≤ energy (u 0) E ∧ Real.exp (-K) ≤ energy (u 0) (annulus 0 1 K)
def Persistence (a : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico 0 T) → ∀ x ∈ singularSet u T,
    ∃ v : Space → Space, weakTrace u T v ∧ ∀ r : ℝ, 0 < r → r ≤ Real.sqrt T →
      let K := (2 + tail u T a r)^C
      ∀ t ∈ Icc (T - r^2/K) T, r * Real.exp (-K) ≤ energy (if t = T then v else u t) (annulus x (r/2) (K*r))
def GlobalBound : Prop := ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ T A : ℝ, 0 < T → 2 ≤ A →
    ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Icc 0 T) → critical u univ (Icc 0 T) A →
    ∀ t ∈ Ioc 0 T, ∀ x : Space, t ^ (((1 : ℝ) + j) / 2) * jet u j t x ≤ doubleExp C A
def breaksDown (u : Velocity) (p : Pressure) (T : ℝ) : Prop :=
  ¬ ∃ (S : ℝ) (v : Velocity) (q : Pressure), T < S ∧ ClassicalFlow v q (Icc 0 S) ∧
    EqOn u v (Ico 0 T) ∧ EqOn p q (Ico 0 T)
def GlobalOrlicz : Prop := ∃ θ β : ℝ, 0 < θ ∧ 0 < β ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico 0 T) → breaksDown u p T → orliczBlowup u univ T θ β
def lowerDensity (H : ℝ → ℝ) (r₀ L η : ℝ) : Prop := ∀ᶠ ρ in 𝓝[>] (0 : ℝ), η * Real.log (r₀/ρ) ≤
    ∫ r in Icc ρ r₀, {s | H s ≤ L}.indicator (fun s => s⁻¹) r
def DensityBound (a : ℝ) : Prop := ∀ L η : ℝ, 0 ≤ L → 0 < η → ∃ c : ℝ, 0 < c ∧
  ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico 0 T) →
    ∀ x ∈ singularSet u T, ∀ r₀ : ℝ, 0 < r₀ → r₀ < Real.sqrt T →
    lowerDensity (tail u T a) r₀ L η → ∀ B : Set Space,
    IsOpen B → x ∈ B → ∀ᶠ t in 𝓝[<] T, c * Real.log ((T-t)⁻¹) ≤ cubeMass (u t) B
def LocalBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (r A : ℝ), 0 < r → 2 ≤ A →
    ∀ (u : Velocity) (p : Pressure) (x : Space) (t : ℝ), localFlow u p x t r →
    critical u (ball x (4*r)) (Icc (t-4*r^2) t) A →
    ∀ s ∈ Icc (t-r^2) t, ∀ y ∈ ball x r, r * ‖u s y‖ ≤ doubleExp C A
def energyInequality (u : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ) : Prop :=
  ∀ φ : Pressure, ContDiff ℝ ∞ (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ I ×ˢ Ω → (∀ s x, 0 ≤ φ s x) →
    (∫ s in I, ∫ x in Ω, 2 * gradSq (u s) x * φ s x) ≤
      ∫ s in I, ∫ x in Ω, ‖u s x‖^2 * (deriv (fun t => φ t x) s + lap (φ s) x) +
        (‖u s x‖^2 + 2*p s x) * inner ℝ (u s x) (grad (φ s) x)
def suitableTo (u : Velocity) (p : Pressure) (Ω : Set Space) (T τ : ℝ) : Prop :=
  energyInequality u p Ω (Ioo (T-τ) T) ∧ ∀ (x : Space) (r σ : ℝ), 0 < r → closedBall x r ⊆ Ω → 0 < σ → σ < τ →
    let I := Ioo (T-σ) T
    let B := ball x r
    (∃ M : ℝ, ∀ t ∈ I, energy (u t) B ≤ M) ∧
    IntegrableOn (fun z : ℝ × Space => gradSq (u z.1) z.2) (I ×ˢ B) volume ∧
    MemLp (Function.uncurry p) (3/2) (volume.restrict (I ×ˢ B))
def LocalOrlicz : Prop := ∃ θ β : ℝ, 0 < θ ∧ 0 < β ∧ ∀ Ω : Set Space, IsOpen Ω → ∀ T τ : ℝ, 0 < τ →
    ∀ (u : Velocity) (p : Pressure), Solution u p Ω (Ioo (T-τ) T) →
    suitableTo u p Ω T τ → ∀ x : Space, singular u Ω (Ioo (T-τ) T) T x →
    ∀ B : Set Space, B ∈ 𝓝 x → B ⊆ Ω → orliczBlowup u B T θ β
def SingularCount (a : ℝ) : Prop :=
  ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico 0 T) →
    (∀ r ∈ Ioo 0 (Real.sqrt T), ∃ z : Finset Space, (z.card : ℝ) ≤ C * tail u T a r ∧
      ∀ x ∈ singularSet u T, ∃ y ∈ z, dist x y < C * (1+(tail u T a r)^(5/3 : ℝ))*r) ∧
    (∀ F : Finset Space, ↑F ⊆ singularSet u T → (F.card : ℝ≥0∞) ≤
      ENNReal.ofReal C * liminf (fun r => ENNReal.ofReal (tail u T a r)) (𝓝[>] 0)) ∧
    ENNReal.ofReal C * liminf (fun r => ENNReal.ofReal (tail u T a r)) (𝓝[>] 0) ≤
      ENNReal.ofReal C' * liminf (fun s => weakCube (u s)) (𝓝[<] T)
def JointConcentration : Prop := ∃ a μ : ℝ, 0 < a ∧ 0 < μ ∧ AnnularConcentration a μ ∧
    Persistence a ∧ DensityBound a ∧ SingularCount a
def backward {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : ℝ → Space → E) (t : ℝ) (x : Space) : E :=
  deriv (fun s => u s x) t + lap (u t) x
def intensity (g : Pressure) (t : ℝ) (x : Space) : ℝ :=
  deriv (fun s => g s x) t - lap (g t) x - ‖grad (g t) x‖^2
def hessianPair (g : Space → ℝ) (v : Space → Space) (x : Space) : ℝ :=
  ∑ i, ∑ j, dx (dx g i) j x * inner ℝ (dx v i x) (dx v j x)
def weightedEnergy (v : Velocity) (g : Pressure) (t : ℝ) : ℝ :=
  ∫ x, (gradSq (v t) x + intensity g t x / 2 * ‖v t x‖^2) * Real.exp (g t x)
def Tao41 : Prop := ∀ (v : Velocity) (g : Pressure), ContDiff ℝ ∞ (Function.uncurry v) →
    ContDiff ℝ ∞ (Function.uncurry g) → ∀ t₁ t₂ : ℝ, t₁ < t₂ →
    (∃ K : Set Space, IsCompact K ∧ ∀ s ∈ Icc t₁ t₂, ∀ x ∉ K, v s x = 0) →
    (∫ s in Icc t₁ t₂, ∫ x, (backward (intensity g) s x / 2 * ‖v s x‖^2 +
      2 * hessianPair (g s) (v s) x) * Real.exp (g s x)) ≤
    (1/2 : ℝ) * (∫ s in Icc t₁ t₂, ∫ x, ‖backward v s x‖^2 * Real.exp (g s x)) +
      (weightedEnergy v g t₂ - weightedEnergy v g t₁)
def gaussianDensity (v : Velocity) (T t : ℝ) (x : Space) : ℝ := T⁻¹ * ‖v t x‖^2 + gradSq (v t) x
def gaussianBulk (v : Velocity) (T r : ℝ) : ℝ := ∫ t in Icc 0 T, ∫ x in closedBall 0 r, gaussianDensity v T t x
def gaussianEnd (v : Velocity) (r t₁ : ℝ) : ℝ :=
  ∫ x in closedBall 0 r, ‖v 0 x‖^2 * t₁^(-(3/2 : ℝ)) * Real.exp (-‖x‖^2 / (4*t₁))
def gaussianObserved (v : Velocity) (T r t₀ : ℝ) : ℝ := ∫ t in Icc t₀ (2*t₀), ∫ x in closedBall 0 (r/2),
    gaussianDensity v T t x * Real.exp (-‖x‖^2 / (4*t))
def Tao43 : Prop := ∃ C₀ C : ℝ, 1 ≤ C₀ ∧ 1 ≤ C ∧ ∀ (T r : ℝ), 0 < T → 0 < r → 4000*T ≤ r^2 → ∀ (v : Velocity),
    ContDiff ℝ ∞ (Function.uncurry v) → (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall 0 r,
      ‖backward v t x‖ ≤ (C₀*T)⁻¹ * ‖v t x‖ + (Real.sqrt (C₀*T))⁻¹ * Real.sqrt (gradSq (v t) x)) →
    let t₀ := T/20000
    ∀ t₁ : ℝ, 0 < t₁ → t₁ ≤ t₀ →
    gaussianObserved v T r t₀ ≤ C * (Real.exp (-r^2/(500*t₀)) * gaussianBulk v T r +
      t₀^(3/2 : ℝ) * (Real.exp 1 * t₀/t₁)^(C*r^2/t₀) * gaussianEnd v r t₁)
def driftEquation (v a : Velocity) (p : Pressure) : Prop := ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ x ∈ ball (0 : Space) 1,
    divV (a t) x = 0 ∧ divV (v t) x = 0 ∧
    deriv (fun s => v s x) t - lap (v t) x + fderiv ℝ (v t) x (a t x + v t x) +
      fderiv ℝ (a t) x (v t x) + grad (p t) x = 0
def cylMeasure (r : ℝ) : Measure (ℝ × Space) := volume.restrict (Ioc (-r^2) 0 ×ˢ ball 0 r)
def cylNorm {E : Type} [NormedAddCommGroup E] (v : ℝ → Space → E) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm (Function.uncurry v) p (cylMeasure 1)).toReal
def JiaSverak21 : Prop := ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (v a : Velocity) (p : Pressure),
    smooth v (closedBall 0 1) (Icc (-1) 0) → smooth a (closedBall 0 1) (Icc (-1) 0) →
    smooth p (closedBall 0 1) (Icc (-1) 0) →
    driftEquation v a p → cylNorm v 3 + cylNorm p (3/2) + cylNorm a 6 ≤ ε →
    ∀ t ∈ Ioc (-1/4 : ℝ) 0, ∀ x ∈ ball (0 : Space) (1/2), ‖v t x‖ ≤ C
def pairing (v φ : Space → Space) := ∫ x, inner ℝ (v x) (φ x)
def solenoidalTest (φ : Space → Space) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ ∀ x, divV φ x = 0
def balance (u : Velocity) (φ : Space → Space) (t : ℝ) :=
  ∫ x, inner ℝ (u t x) (lap φ x) + inner ℝ (u t x) (fderiv ℝ φ x (u t x))
def EnergyInequality : Prop := ∀ (u : Velocity) (p : Pressure) (T : ℝ), 0 < T → ClassicalFlow u p (Ico 0 T) →
    ∀ t ∈ Ico 0 T, energy (u t) univ ≤ energy (u 0) univ
def WeakBalance : Prop := ∀ (u : Velocity) (p : Pressure) (T : ℝ), ClassicalFlow u p (Ico 0 T) →
    ∀ φ, solenoidalTest φ → ∀ s t : ℝ, 0 < s → s ≤ t → t < T →
      pairing (u t) φ - pairing (u s) φ = ∫ τ in Icc s t, balance u φ τ
def HelmholtzDensity : Prop := ∀ ψ : Space → Space, MemLp ψ 2 volume → ∀ ε : ℝ, 0 < ε →
    ∃ φ, solenoidalTest φ ∧ ∀ v : Space → Space, ContDiff ℝ ∞ v → MemLp v 2 volume → (∀ x, divV v x = 0) →
      |pairing v ψ - pairing v φ| ≤ ε * Real.sqrt (energy v univ)
def WeakCompactness : Prop := ∀ v : ℕ → Space → Space, (∀ i, MemLp (v i) 2 volume) →
    (∃ M : ℝ, ∀ i, energy (v i) univ ≤ M) → ∃ (f : Space → Space) (σ : ℕ → ℕ), MemLp f 2 volume ∧ StrictMono σ ∧
      ∀ ψ : Space → Space, MemLp ψ 2 volume → Tendsto (fun n => pairing (v (σ n)) ψ) atTop (𝓝 (pairing f ψ))
def LocalCompactness : Prop := ∀ (v : ℕ → Space → Space) (E : Set Space) (K : ℝ), IsCompact E →
    (∀ n, ContDiff ℝ ∞ (v n)) → (∀ n, ∀ x ∈ E, ∀ y ∈ ball x 1, ‖v n y‖ + Real.sqrt (gradSq (v n) y) ≤ K) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → energy (v (σ n) - v (σ m)) E ≤ ε
def SmoothExtension : Prop := ∀ K : Set (ℝ × Space), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∀ f : ℝ × Space → Space, ContDiffOn ℝ ∞ f K →
    ∃ F : ℝ × Space → Space, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ EqOn F f K
namespace Lattice
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}
noncomputable def lat (L : ℝ) (k : Fin n → ℤ) : Space n := WithLp.toLp 2 fun i => L * k i
end Lattice
abbrev Site := Fin 3 → ℤ
def point (k : Site) : Space := Lattice.lat 1 k
def unitCube (k : Site) : Set Space := {x | ∀ i, x i - point k i ∈ Ico (-(1/2 : ℝ)) (1/2)}
def heat (s : ℝ) (x : Space) : ℝ := (4 * Real.pi * s)^(-(3/2 : ℝ)) * Real.exp (-‖x‖^2/(4*s))
def projected (s : ℝ) (i j k : Fin 3) (x : Space) : ℝ := (if i = j then dx (heat s) k x else 0) +
    ∫ σ in Ioi s, dx (dx (dx (heat σ) k) j) i x
def convectiveTerm (v : Velocity) (t : ℝ) (x : Space) (i : Fin 3) : ℝ :=
  ∫ s in Ioo (-1) t, ∫ y : Space, ∑ j, ∑ k, projected (t-s) i j k (x-y) * v s y j * v s y k
def smallMild (v : Velocity) (a₀ : ℝ) : Prop :=
  smooth v univ (Ioc (-1) 0) ∧ (∀ t ∈ Ioc (-1 : ℝ) 0, ∀ x, ‖v t x‖ ≤ a₀) ∧
  ∃ f : Space → Space, Measurable f ∧ (∃ M : ℝ, ∀ᵐ x ∂volume, ‖f x‖ ≤ M) ∧
    ∀ t ∈ Ioc (-1 : ℝ) 0, ∀ x : Space, ∀ i : Fin 3,
      v t x i = (∫ y, heat (t+1) (x-y) * f y i) - convectiveTerm v t x i
def splitEnergy (u : Velocity) (a₀ M : ℝ) : Prop := ∃ v : Velocity, smallMild v a₀ ∧
    let w := u - v
    IntegrableOn (fun z : ℝ × Space => gradSq (w z.1) z.2) (Ioc (-1) 0 ×ˢ univ) volume ∧
    ∀ t ∈ Ioc (-1 : ℝ) 0, Integrable (fun x => ‖w t x‖^2) volume ∧
      energy (w t) univ + (∫ s in Ioc (-1 : ℝ) 0, ∫ x, gradSq (w s) x) ≤ M
def sourceInterval (u : Velocity) (k : Site) (P start t₁ t₂ : ℝ) : Prop :=
  start + P⁻¹ ≤ t₁ ∧ t₂ ≤ -P⁻¹ ∧ P⁻¹ ≤ t₂-t₁ ∧
  ∀ t ∈ Icc t₁ t₂, (∀ x : Space, ‖u t x‖ + Real.sqrt (gradSq (u t) x) + jet u 2 t x ≤ P) ∧
    P⁻¹ ≤ energy (curl (u t)) (ball (point k) P)
def epoch (u : Velocity) (J : Set ℝ) (μ P start : ℝ) (D : Finset Site) : Prop :=
  4 ≤ P ∧ -(3/4) ≤ start ∧ start ≤ -(1/2) - 1/(4*P) ∧ (D.card : ℝ) ≤ P ∧
    (∀ t ∈ J, start ≤ t → ∀ x : Space, (∀ k ∈ D, ∀ y ∈ unitCube k, 10 ≤ dist x y) →
      ‖u t x‖ ≤ μ ∧ Real.sqrt (gradSq (u t) x) + jet u 2 t x ≤ P) ∧
    (∀ k ∈ D, ∃ t₁ t₂, sourceInterval u k P start t₁ t₂)
def EpochTheorem : Prop := ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
  ∃ a a₀ C : ℝ, 0 < a ∧ a < a₀ ∧ 0 < C ∧ ∀ M : ℝ, 2 ≤ M →
    ∀ (u : Velocity) (p : Pressure) (J : Set ℝ), ClassicalFlow u p J →
    ((J = Icc (-1) 0 ∧ (tailEnergy (u (-1)) a ≤ M ∨ splitEnergy u a₀ M)) ∨
     (J = Ico (-1) 0 ∧ tailEnergy (u (-1)) a ≤ M)) → ∃ s D, epoch u J μ (C*M^C) s D
def Transfer : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : Velocity) (p : Pressure) (k : Site) (P s t₁ t₂ : ℝ),
    4 ≤ P → Solution u p univ (Icc t₁ t₂) → sourceInterval u k P s t₁ t₂ →
    ∃ t₃ t₄ : ℝ, t₁ ≤ t₃ ∧ t₄ ≤ t₂ ∧ P^(-C) ≤ t₄-t₃ ∧ ∀ y : Space, ∀ t ∈ Icc t₃ t₄,
      Real.exp (-C * (2+P+dist y (point k))^C) ≤ energy (curl (u t)) (ball y 1)
def q : ℝ := 1 / 10000
def box (α : ℝ) : Set Space := {x | 1 < x 0 ∧ x 0 < 4*α/q ∧ x 1 ^ 2 + x 2 ^ 2 < (4*α^2/q)^2}
def inSlab (v : Velocity) (S P α b : ℝ) : Prop := smooth v (closure (box α)) (Icc 0 S) ∧
  ∀ t ∈ Ioo (0 : ℝ) S, ∀ x ∈ box α, ‖backward v t x‖ ≤ b * Real.sqrt (gradSq (v t) x) + P * ‖v t x‖ ∧
    ‖v t x‖ + Real.sqrt (gradSq (v t) x) ≤ P
def SlabEstimate : Prop := ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ S P α m d : ℝ,
    1/2 ≤ S → S ≤ 1 → 1 ≤ P → 100*(1+P^2) ≤ α → 0 < m → m ≤ S →
    4 ≤ d → 20 ≤ m*d → d ≤ m*α/4 → ∀ v : Velocity, inSlab v S P α b →
    (∫ t in Icc 0 (S-m), energy (v t) (ball (d • direction 0) 1)) ≤ C*α^10 * Real.exp (-α*m*d/4) +
      C*Real.exp (C*α^2) * energy (v 0) (box α)
structure Cutoff (U : Set Space) (χ : Space → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  supp : tsupport χ ⊆ U
  range : ∀ x, χ x ∈ Icc 0 1
  plateau : ∀ x : Space, ball x (1/2) ⊆ U → χ =ᶠ[𝓝 x] (fun _ => 1)
  first : ∀ i x, |dx χ i x| ≤ C
  second : ∀ x, |lap χ x| ≤ C
def SmoothCutoffs : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ U : Set Space, IsOpen U → Bornology.IsBounded U →
    ∃ χ : Space → ℝ, Cutoff U χ C
def dilate (f : Space → Space) (x : Space) (r : ℝ) : Space → Space := fun y => r • f (x + r • y)
def rescale (u : Velocity) (x : Space) (t r : ℝ) : Velocity := fun s => dilate (u (t+r^2*s)) x r
def rescalePressure (p : Pressure) (x : Space) (t r : ℝ) : Pressure := fun s y => r^2 * p (t+r^2*s) (x+r • y)
def ClassicalScaling : Prop := ∀ (u : Velocity) (p : Pressure) (I J : Set ℝ), ClassicalFlow u p I →
    OrdConnected I → OrdConnected J → (interior J).Nonempty →
    ∀ (x : Space) (t r : ℝ), 0 < r → (∀ s ∈ J, t+r^2*s ∈ I) →
    ClassicalFlow (rescale u x t r) (rescalePressure p x t r) J
def forwardHeat (w : Velocity) (s : ℝ) (x : Space) := deriv (fun t => w t x) s - lap (w s) x
def vorticity (u : Velocity) : Velocity := fun t => curl (u t)
def VorticityEquation : Prop := ∀ (u : Velocity) (p : Pressure) (Ω : Set Space) (I : Set ℝ),
    IsOpen Ω → Solution u p Ω I → smooth (vorticity u) Ω I ∧
    ∀ s ∈ interior I, ∀ x ∈ Ω, forwardHeat (vorticity u) s x =
      fderiv ℝ (u s) x (vorticity u s x) - fderiv ℝ (vorticity u s) x (u s x)
def SolenoidalDist (f : Space → Space) : Prop := ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x : Space, inner ℝ (f x) (grad φ x) = 0
def SmoothFiniteEnergy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : ℝ → Space → E) (I : Set ℝ) : Prop := smooth v univ I ∧ finiteEnergy v I
def MildContraction : Prop := ∃ ε_mild : ℝ, 0 < ε_mild ∧ ∀ (t₀ B : ℝ) (f₀ : Space → Space), 0 ≤ B → B ≤ ε_mild →
      Measurable f₀ → MemLp f₀ 2 volume → (∀ᵐ x ∂volume, ‖f₀ x‖ ≤ B) → SolenoidalDist f₀ →
      ∃ (v : Velocity) (q : Pressure), ClassicalFlow v q (Ioc t₀ (t₀ + 1)) ∧
        (∀ t ∈ Ioc t₀ (t₀ + 1), ∀ x : Space, ‖v t x‖ ≤ 2 * B) ∧
        (∀ t ∈ Ioc t₀ (t₀ + 1), ∀ x : Space, ∀ i : Fin 3,
          v t x i = (∫ y : Space, heat (t - t₀) (x - y) * f₀ y i) - ∫ s in Ioo t₀ t, ∫ y : Space, ∑ j, ∑ k,
              projected (t - s) i j k (x - y) * v s y j * v s y k) ∧
        Tendsto (fun t => eLpNorm (v t - f₀) 2 volume) (𝓝[>] t₀) (𝓝 0)
def IncompressibleEnergyTesting : Prop := (∀ (t₁ t₂ : ℝ) (w : Velocity),
    t₁ < t₂ → SmoothFiniteEnergy w (Icc t₁ t₂) → IntegrableOn (fun z : ℝ × Space =>
      inner ℝ (deriv (fun τ => w τ z.2) z.1) (w z.1 z.2)) (Ioo t₁ t₂ ×ˢ univ) volume ∧
    (1 / 2 : ℝ) * energy (w t₂) univ - (1 / 2 : ℝ) * energy (w t₁) univ =
      ∫ s in Ioo t₁ t₂, ∫ x : Space, inner ℝ (deriv (fun τ => w τ x) s) (w s x)) ∧
  (∀ (t₁ t₂ : ℝ) (w : Velocity), t₁ < t₂ → SmoothFiniteEnergy w (Icc t₁ t₂) → ∀ s ∈ Ioo t₁ t₂,
      Integrable (fun x : Space => inner ℝ (lap (w s) x) (w s x)) volume ∧
      ∫ x : Space, inner ℝ (lap (w s) x) (w s x) = - ∫ x : Space, gradSq (w s) x) ∧
  (∀ (t₁ t₂ : ℝ) (w : Velocity) («π» : Pressure),
    t₁ < t₂ → SmoothFiniteEnergy w (Icc t₁ t₂) → SmoothFiniteEnergy «π» (Icc t₁ t₂) →
    ∀ s ∈ Ioo t₁ t₂, (∀ x : Space, divV (w s) x = 0) →
      Integrable (fun x : Space => inner ℝ (grad («π» s) x) (w s x)) volume ∧
      ∫ x : Space, inner ℝ (grad («π» s) x) (w s x) = 0) ∧ (∀ (t₁ t₂ : ℝ) (a b c : Velocity),
    t₁ < t₂ → SmoothFiniteEnergy a (Icc t₁ t₂) →
    SmoothFiniteEnergy b (Icc t₁ t₂) → SmoothFiniteEnergy c (Icc t₁ t₂) →
    ∀ s ∈ Ioo t₁ t₂, (∀ x : Space, divV (a s) x = 0) →
      Integrable (fun x : Space => inner ℝ (fderiv ℝ (b s) x (a s x)) (c s x)) volume ∧
      ∫ x : Space, inner ℝ (fderiv ℝ (b s) x (a s x)) (c s x) =
        - ∫ x : Space, inner ℝ (fderiv ℝ (c s) x (a s x)) (b s x))
def Sobolev3D : Prop := ∃ C_Sob : ℝ, 0 < C_Sob ∧ ∀ g : Space → Space, ContDiff ℝ ∞ g → MemLp g 2 volume →
      Integrable (fun x : Space => gradSq g x) volume → MemLp g 6 volume ∧
        (eLpNorm g 6 volume).toReal ≤ C_Sob * Real.sqrt (∫ x : Space, gradSq g x)
def Charge (a : ℝ) : Prop := ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ T : ℝ, 0 < T → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico 0 T) → ∀ r ∈ Ioo 0 (Real.sqrt T), ∀ x ∈ singularSet u T,
    ∃ y : Space, dist x y ≤ D * (1+(tail u T a r)^(5/3 : ℝ))*r ∧
      c*r ≤ energy (u (T-r^2)) (ball y (2*r) ∩ {z | a/(2*r) < ‖u (T-r^2) z‖})
def weakPower (v : Space → Space) (p : ℝ) : ℝ≥0∞ :=
  ⨆ s : ℝ, ⨆ _ : 0 < s, ENNReal.ofReal (s^p) * volume {x | s < ‖v x‖}
def heatKernel (τ : ℝ) (z : Space) : ℝ := (4 * Real.pi * τ) ^ (-(3 : ℝ) / 2) * Real.exp (- ‖z‖ ^ 2 / (4 * τ))
def oseenKernel (τ : ℝ) (z : Space) (i j k : Fin 3) : ℝ := (if i = j then dx (heatKernel τ) k z else 0) +
    ∫ σ in Ioi τ, dx (dx (dx (heatKernel σ) k) j) i z
def oseenBilinear (τ : ℝ) (z v w : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 3 => ∑ j : Fin 3, ∑ k : Fin 3, oseenKernel τ z i j k * v j * w k)
structure MildSolution (w : Velocity) (u₀ : Space → Space) (t₀ t₁ : ℝ) : Prop where
  lt_time : t₀ < t₁
  init : ∀ x : Space, w t₀ x = u₀ x
  continuous_on : ContinuousOn (Function.uncurry w) (Icc t₀ t₁ ×ˢ univ)
  bounded : ∃ B : ℝ, ∀ t ∈ Icc t₀ t₁, ∀ x : Space, ‖w t x‖ ≤ B
  linear_integrable : ∀ t ∈ Ioc t₀ t₁, ∀ x : Space,
    Integrable (fun y : Space => heatKernel (t - t₀) (x - y) • u₀ y) volume
  spatial_integrable : ∀ t ∈ Ioc t₀ t₁, ∀ s ∈ Ioo t₀ t, ∀ x : Space,
    Integrable (fun y : Space => oseenBilinear (t - s) (x - y) (w s y) (w s y)) volume
  time_integrable : ∀ t ∈ Ioc t₀ t₁, ∀ x : Space,
    IntegrableOn (fun s : ℝ => ∫ y : Space, oseenBilinear (t - s) (x - y) (w s y) (w s y)) (Ioo t₀ t) volume
  duhamel : ∀ t ∈ Ioc t₀ t₁, ∀ x : Space, w t x = (∫ y : Space, heatKernel (t - t₀) (x - y) • u₀ y) -
      ∫ s in Ioo t₀ t, ∫ y : Space, oseenBilinear (t - s) (x - y) (w s y) (w s y)
structure BoundedMildWellPosed : Prop where
  existence : ∃ c : ℝ, 0 < c ∧ ∀ (t₀ M : ℝ), 0 < M → ∀ (u₀ : Space → Space),
      ContDiff ℝ ∞ u₀ → (∀ x : Space, divV u₀ x = 0) → (∀ x : Space, ‖u₀ x‖ ≤ M) →
      ∃ w : Velocity, MildSolution w u₀ t₀ (t₀ + c / M ^ 2) ∧
        ∀ t ∈ Icc t₀ (t₀ + c / M ^ 2), ∀ x : Space, ‖w t x‖ ≤ 2 * M
  of_classicalFlow : ∀ (u : Velocity) (p : Pressure) (t₀ t₁ : ℝ),
    t₀ < t₁ → ClassicalFlow u p (Icc t₀ t₁) → MildSolution u (u t₀) t₀ t₁
  unique : ∀ (w₁ w₂ : Velocity) (u₀ : Space → Space) (t₀ t₁ : ℝ),
    MildSolution w₁ u₀ t₀ t₁ → MildSolution w₂ u₀ t₀ t₁ → ∀ t ∈ Icc t₀ t₁, ∀ x : Space, w₁ t x = w₂ t x
def BoundedClassicalContinuation : Prop := ∀ (T : ℝ), 0 < T → ∀ (u : Velocity) (p : Pressure),
    ClassicalFlow u p (Ico 0 T) → (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x : Space, ‖u t x‖ ≤ B) → ¬ breaksDown u p T
namespace Counting
abbrev Region := Set (ℝ × Space)
def region (S : Set Space) (t : ℝ) : Region := Ioo (-1) t ×ˢ S
def tube (k : Site) (r t : ℝ) := region (ball (point k) r) t
def density {E : Type} [NormedAddCommGroup E] (u : ℝ → Space → E) (p : ℝ) (z : ℝ × Space) := ‖u z.1 z.2‖^p
def moment {E : Type} [NormedAddCommGroup E] (u : ℝ → Space → E) (p : ℝ) (S : Region) := ∫ z in S, density u p z
def cubic (u : Velocity) (S : Region) := moment u 3 S ^ (2/3:ℝ)
def pressureSize (p : Pressure) (S : Region) := moment p (3/2) S ^ (2/3:ℝ)
def gRow (w : Velocity) (k : Site) := moment w (10/3) (tube k 1 0) ^ (3/5:ℝ)
def kinetic (u : Velocity) (k : Site) (s : ℝ) := energy (u s) (ball (point k) 1)
def dissipation (u : Velocity) (k : Site) (s : ℝ) := ∫ z in tube k 1 s, gradSq (u z.1) z.2
def total (u : Velocity) (k : Site) (s : ℝ) := kinetic u k s + dissipation u k s
def gauge (p : Pressure) (h : ℝ → ℝ) : Pressure := fun s y => p s y - h s
def flux (u : Velocity) (q : Pressure) (S : Region) := ∫ z in S, ‖u z.1 z.2‖ * |q z.1 z.2|
def CutoffEnergyInequality : Prop := ∃ L : ℝ, 1 ≤ L ∧ ∀ (u : Velocity) (p : Pressure),
    Solution u p univ (Ico (-1) 0) → ∀ (k : Site) (x : ℝ), x ∈ Ico (-1) 0 →
    ∀ h : ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 0) → IntegrableOn (density (gauge p h) (3/2)) (tube k 2 x) →
    ∀ s ∈ Icc (-1) x, total u k s ≤ L * (energy (u (-1)) (ball (point k) 2) + moment u 2 (tube k 2 x) +
        moment u 3 (tube k 2 x) + flux u (gauge p h) (tube k 2 x))
def BallSobolev : Prop := ∃ S : ℝ, 1 ≤ S ∧ ∀ (u : Velocity), smooth u univ (Ico (-1) 0) →
    ∀ (k : Site) (x B : ℝ), x ∈ Ico (-1) 0 → 0 ≤ B →
    (∀ s ∈ Icc (-1) x, kinetic u k s ≤ B) → dissipation u k x ≤ B → cubic u (tube k 1 x) ≤ S*B
structure CompactCylinderCalculus : Prop where
  total_cont : ∀ (u : Velocity), smooth u univ (Ico (-1) 0) →
    ∀ x ∈ Ico (-1:ℝ) 0, ∀ k : Site, ContinuousOn (total u k) (Icc (-1) x)
  kinetic_cont : ∀ (u : Velocity), smooth u univ (Ico (-1) 0) →
    ∀ x ∈ Ico (-1:ℝ) 0, ∀ k : Site, ContinuousOn (kinetic u k) (Icc (-1) x)
  kinetic_integral : ∀ (u : Velocity), smooth u univ (Ico (-1) 0) → ∀ x ∈ Ico (-1:ℝ) 0, ∀ k : Site,
      moment u 2 (tube k 1 x) = ∫ s in (-1:ℝ)..x, kinetic u k s
structure HolderOnBalls (D : ℝ) : Prop where
  lower : ∀ (u : Velocity) (k : Site) (x : ℝ), x ∈ Ico (-1) 0 → IntegrableOn (density u 3) (tube k 1 x) →
    moment u 2 (tube k 1 x) ≤ D * cubic u (tube k 1 x)
  higher : ∀ (w : Velocity) (k : Site) (x : ℝ), x ∈ Ico (-1) 0 →
    AEStronglyMeasurable (Function.uncurry w) (volume.restrict (tube k 1 0)) →
    IntegrableOn (density w (10/3)) (tube k 1 0) → IntegrableOn (density w 3) (tube k 1 x) ∧
    cubic w (tube k 1 x) ≤ D * gRow w k
  bounded : ∀ (v : Velocity) (k : Site) (x b : ℝ), x ∈ Ico (-1) 0 → 0 ≤ b →
    ContinuousOn (Function.uncurry v) (tube k 1 x) → (∀ z ∈ tube k 1 x, ‖v z.1 z.2‖ ≤ b) →
    IntegrableOn (density v 3) (tube k 1 x) ∧ cubic v (tube k 1 x) ≤ D*b^2
  triangle : ∀ (v w : Velocity) (S : Region), IntegrableOn (density v 3) S → IntegrableOn (density w 3) S →
    cubic (v+w) S ≤ 2*(cubic v S + cubic w S)
  pairing : ∀ (u : Velocity) (q : Pressure) (S : Region),
    IntegrableOn (density u 3) S → IntegrableOn (density q (3/2)) S →
    flux u q S ≤ √(cubic u S) * pressureSize q S
def HalfScaleNorms : Prop := ∃ D : ℝ, 1 ≤ D ∧ ∀ t ∈ Ioo (-1/2:ℝ) 0, ∀ (u : Velocity) (q : Pressure),
    ContinuousOn (Function.uncurry u) (tube 0 2 t) → ContinuousOn (Function.uncurry q) (tube 0 2 t) →
    IntegrableOn (density u 3) (tube 0 2 t) → IntegrableOn (density q (3/2)) (tube 0 2 t) →
    cylNorm (rescale u 0 t (1/2)) 3 ≤ D*√(cubic u (tube 0 2 t)) ∧
    cylNorm (rescalePressure q 0 t (1/2)) (3/2) ≤ D*pressureSize q (tube 0 2 t)
def averagePressure (c : Space) (q : Pressure) (s : ℝ) := (volume.real (ball c 2))⁻¹ * ∫ y in ball c 2, q s y
def centered (c : Space) (q : Pressure) : Pressure := gauge q (averagePressure c q)
def window (c : Space) (x : ℝ) := region (ball c 2) x
structure WholeRiesz where
  op : Velocity → Set Space → Pressure
  kernel : Space → Space → ℝ
  coeff : ℝ
  pos : 0 < coeff
  regular : ∀ (c y z v : Space), 4 < dist c z → y ∈ ball c 2 → |kernel (y-z) v - kernel (c-z) v| ≤
      coeff * dist y c * (dist c z ^ 4)⁻¹ * ‖v‖^2
  far : ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico (-1) 0) →
    ∀ (c : Space) (S : Set Space), MeasurableSet S → (∀ z ∈ S, 4 < dist c z) →
    ∀ s ∈ Ioo (-1:ℝ) 0, ∀ y ∈ ball c 2, IntegrableOn (fun z => kernel (y-z) (u s z)) S ∧
      op u S s y = ∫ z in S, kernel (y-z) (u s z)
  slice_integrable : ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico (-1) 0) →
    ∀ (S : Set Space), MeasurableSet S → ∀ (c : Space), ∀ s ∈ Ioo (-1:ℝ) 0, IntegrableOn (op u S s) (ball c 2)
  bounded : ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico (-1) 0) →
    ∀ (S : Set Space), MeasurableSet S → ∀ (c b : Space), S ⊆ ball b 1 → ∀ x ∈ Ico (-1:ℝ) 0,
      IntegrableOn (density (centered c (op u S)) (3/2)) (window c x) ∧
      pressureSize (centered c (op u S)) (window c x) ≤ coeff * cubic u (region (ball b 1) x)
  representation : ∀ (u : Velocity) (p : Pressure), ClassicalFlow u p (Ico (-1) 0) →
    ∀ (c : Space), ContDiffOn ℝ ∞ (averagePressure c p) (Ioo (-1) 0) ∧ ∀ x ∈ Ico (-1:ℝ) 0,
      IntegrableOn (density (centered c p) (3/2)) (window c x) ∧
      ∀ (S : Site → Set Space), (∀ j, MeasurableSet (S j)) →
        Pairwise (Function.onFun Disjoint S) → (⋃ j, S j) = univ → Tendsto (fun F : Finset Site =>
          pressureSize (∑ j ∈ F, centered c (op u (S j))) (window c x))
          atTop (𝓝 (pressureSize (centered c p) (window c x)))
def CenteredHolder : Prop := ∃ D : ℝ, 1 ≤ D ∧ ∀ (q : Pressure) (u : Velocity) (b c : Space) (M x : ℝ),
    0 ≤ M → x ∈ Ico (-1) 0 → ContinuousOn (Function.uncurry u) (Icc (-1) x ×ˢ closedBall b 1) →
    (∀ s ∈ Ioo (-1) x, IntegrableOn (q s) (ball c 2)) →
    IntegrableOn (density (centered c q) (3/2)) (window c x) → (∀ s ∈ Ioo (-1) x, ∀ y ∈ ball c 2,
      |q s y - q s c| ≤ M * energy (u s) (ball b 1)) →
    pressureSize (centered c q) (window c x) ≤ D*M * cubic u (region (ball b 1) x)
def PressureMinkowski : Prop := ∀ (q : Site → Pressure) (F : Finset Site) (S : Region),
    (∀ j ∈ F, IntegrableOn (density (q j) (3/2)) S) →
    pressureSize (∑ j ∈ F, q j) S ≤ ∑ j ∈ F, pressureSize (q j) S
def gradientMass (v : Space → Space) (S : Set Space) := ∫ x in S, gradSq v x
def sixthMass (v : Space → Space) (S : Set Space) := ∫ x in S, ‖v x‖^6
def SobolevSix : Prop := ∃ S : ℝ, 0 < S ∧ ∀ v : Space → Space, ContDiff ℝ ∞ v →
    MemLp v 2 volume → Integrable (gradSq v) volume → Integrable (fun y => ‖v y‖^6) volume ∧
    sixthMass v univ ≤ (S*gradientMass v univ)^3 ∧ ∀ x : Space, ∀ R : ℝ, 0 < R →
      sixthMass v (ball x R) ^ (1/3:ℝ) ≤ S * (gradientMass v (ball x R) + (R^2)⁻¹*energy v (ball x R))
def gradScale (u : Velocity) (T r : ℝ) := r * gradientMass (u (T-r^2)) univ
structure CountInputs where
  mild : MildContraction
  energyTest : IncompressibleEnergyTesting
  sobolev : Sobolev3D
  calculus : CompactCylinderCalculus
  cutoff : CutoffEnergyInequality
  norms : HalfScaleNorms
  interpolation : BallSobolev
  holder : ∃ D : ℝ, 1 ≤ D ∧ HolderOnBalls D
  riesz : WholeRiesz
  centeredHolder : CenteredHolder
  minkowski : PressureMinkowski
  regularity : JiaSverak21
  scaling : ClassicalScaling
end Counting
namespace Interior
def pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : List (Fin 3) → (Space → E) → Space → E
  | [], f => f
  | i :: α, f => dx (pderivE α f) i
def g0 (u : ℝ) : ℝ := Real.exp (- (u ^ 2 / 4))
def heat1D (τ u : ℝ) : ℝ := (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) * g0 (τ ^ (- (1 / 2 : ℝ)) * u)
def heatKernel (τ : ℝ) (z : Space) : ℝ := ∏ j : Fin 3, heat1D τ (z j)
def oseenKernel (a m ℓ : Fin 3) (τ : ℝ) (z : Space) : ℝ := (if a = m then pderivE [ℓ] (heatKernel τ) z else 0) +
    ∫ σ in Ioi τ, pderivE [a, m, ℓ] (heatKernel σ) z
abbrev Index := List (Fin 3)
abbrev Scalar := ℝ → Space → ℝ
abbrev Kernel := ℝ → Space → ℝ
abbrev Tensor := Fin 3 → Fin 3 → Scalar
def conv (k f : Space → ℝ) (x : Space) := ∫ z, k z * f (x-z)
def times (R : ℝ) := Ioo (-(R^2)) 0
def space (R : ℝ) := ball (0:Space) R
def pd (f : Scalar) (α : Index) : Scalar := fun s => pderivE α (f s)
def component (u : Velocity) (i : Fin 3) : Scalar := fun s x => u s x i
def Reg (f : Space → ℝ) (U : Set Space) (k : ℕ) (B : ℝ) (h : Prop) :=
  ∀ α : Index, α.length ≤ k → ∀ x ∈ U, |pderivE α f x| ≤ B ∧
    (h → ∀ y ∈ U, |pderivE α f x - pderivE α f y| ≤ B*‖x-y‖^(1/2:ℝ))
def SpatialCutoff : Prop := ∀ r R : ℝ, 0 < r → r < R → R < 1 → ∀ (k : ℕ) (B : ℝ), 0 < B →
    ∃ χ : Space → ℝ, ∃ D : ℝ, 0 < D ∧ tsupport χ ⊆ space R ∧ (∀ x ∈ space r, χ x = 1) ∧
      ∀ f : Scalar, smooth f (space R) (times 1) → smooth (fun s x => χ x * f s x) univ (times 1) ∧
        ∀ s ∈ times 1, ∀ h : Prop, Reg (f s) (space R) k B h → Reg (fun x => χ x * f s x) univ k D h
def pot (K : Kernel) (f : Scalar) (a t : ℝ) (x : Space) := ∫ s in Ioo a t, conv (K (t-s)) (f s) x
def TimeRegular (K : Kernel) (f : Scalar) (a t : ℝ) :=
  ∀ x : Space, IntegrableOn (fun s => conv (K (t-s)) (f s) x) (Ioo a t)
def divTensor (F : Tensor) (t : ℝ) (x : Space) : Space := WithLp.toLp 2 (fun i => ∑ j : Fin 3, dx (F i j t) j x)
structure StokesPotential (F : Tensor) (R : ℝ) (w : Velocity) (q : Pressure) : Prop where
  velocity : smooth w univ (times R)
  pressure : smooth q univ (times R)
  div : ∀ t ∈ times R, ∀ x, divV (w t) x = 0
  pde : ∀ t ∈ times R, ∀ x, deriv (fun s => w s x) t + divTensor F t x = lap (w t) x - grad (q t) x
  regular : ∀ t ∈ times R, ∀ a m l α, TimeRegular (oseenKernel a m l) (pd (F m l) α) (-(R^2)) t
  base : ∀ t ∈ times R, ∀ a α x, pd (component w a) α t x =
    -(∑ m, ∑ l, pot (oseenKernel a m l) (pd (F m l) α) (-(R^2)) t x)
  next : ∀ t ∈ times R, ∀ a i α x, pd (component w a) (i :: α) t x =
    -(∑ m, ∑ l, pot (fun τ => dx (oseenKernel a m l τ) i) (pd (F m l) α) (-(R^2)) t x)
def StokesFormula : Prop := ∀ R : ℝ, 0 < R → R < 1 → ∀ F : Tensor, (∀ m l, smooth (F m l) univ (times 1)) →
    (∀ m l, ∀ s ∈ times 1, ∀ x ∉ space R, F m l s x = 0) → ∃ w q, StokesPotential F R w q
def region (r : ℝ) := times r ×ˢ space r
structure CurlCalculus : Prop where
  commutes : ∀ r : ℝ, ∀ v : Velocity, smooth v (space r) (times r) → smooth (vorticity v) (space r) (times r) ∧
    ∀ t ∈ times r, ∀ x ∈ space r, forwardHeat (vorticity v) t x = curl (forwardHeat v t) x
  ibp : ∀ r : ℝ, ∀ v φ : Velocity, smooth v (space r) (times r) →
    ContDiff ℝ ∞ (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ region r → (∫ z in region r, inner ℝ (vorticity v z.1 z.2) (φ z.1 z.2)) =
      ∫ z in region r, inner ℝ (v z.1 z.2) (curl (φ z.1) z.2)
def CaloricMeanValue : Prop := ∀ r R : ℝ, 0 < r → r < R → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ times r, ∀ x ∈ space r, ∀ i : Fin 3, ∀ α : Index, α.length ≤ k →
    ∃ φ : Velocity, ContDiff ℝ ∞ (Function.uncurry φ) ∧
      HasCompactSupport (Function.uncurry φ) ∧ tsupport (Function.uncurry φ) ⊆ region R ∧
      IntegrableOn (fun z : ℝ × Space => ‖curl (φ z.1) z.2‖) (region R) ∧
      (∫ z in region R, ‖curl (φ z.1) z.2‖) ≤ C ∧ ∀ ξ : Velocity, smooth ξ (space R) (times R) →
        (∀ s ∈ times R, ∀ y ∈ space R, forwardHeat ξ s y = 0) → pd (component ξ i) α t x =
          ∫ z in region R, inner ℝ (ξ z.1 z.2) (φ z.1 z.2)
def DivCurlInterior : Prop := ∀ r R : ℝ, 0 < r → r < R → ∀ (k : ℕ) (M N : ℝ), 0 < M → 0 < N →
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space → Space, ContDiffOn ℝ ∞ v (space R) →
      (∀ x ∈ space R, divV v x = 0) → (∀ x ∈ space R, ‖v x‖ ≤ M) →
      (∀ i : Fin 3, Reg (fun x => curl v x i) (space R) (k+1) N False) →
      ∀ i : Fin 3, Reg (fun x => v x i) (space r) k C True
structure InteriorInputs : Prop where
  cutoff : SpatialCutoff
  stokes : StokesFormula
  mean : CaloricMeanValue
  curl : CurlCalculus
  elliptic : DivCurlInterior
end Interior
namespace Regular
def heatFlow (τ : ℝ) (f : Space → Space) (x : Space) : Space :=
  WithLp.toLp 2 (fun i => ∫ y : Space, heat τ (x - y) * f y i)
def oseenStep (τ : ℝ) (F G : Space → Space) (x : Space) : Space := WithLp.toLp 2 (fun i =>
    ∫ y : Space, ∑ j, ∑ m, projected τ i j m (x - y) * F y j * G y m)
def duhamelTerm (F G : Velocity) (s h : ℝ) (x : Space) : Space := WithLp.toLp 2 (fun i =>
    ∫ σ in Ioo 0 h, oseenStep (h - σ) (F (s + σ)) (G (s + σ)) x i)
def HeatSemigroup3D : Prop := ∃ C : ℝ, 0 < C ∧ (∀ (τ : ℝ) (f : Space → Space), 0 < τ → MemLp f 6 volume →
      MemLp (heatFlow τ f) 6 volume ∧ lpNorm (heatFlow τ f) 6 volume ≤ C * lpNorm f 6 volume ∧
      MemLp (heatFlow τ f) ∞ volume ∧
      lpNorm (heatFlow τ f) ∞ volume ≤ C * τ ^ (-(1 / 4 : ℝ)) * lpNorm f 6 volume) ∧
    (∀ (τ : ℝ) (f : Space → Space), 0 < τ → ContDiff ℝ ∞ f → Integrable (fun x => ‖f x‖ ^ 2) volume →
      Integrable (fun x => gradSq f x) volume → MemLp (heatFlow τ f - f) 2 volume ∧
      lpNorm (heatFlow τ f - f) 2 volume ≤ C * τ ^ (1 / 2 : ℝ) * Real.sqrt (∫ x, gradSq f x))
def OseenPropagator3D : Prop := (∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∃ C : ℝ, 0 < C ∧
    ∀ (τ : ℝ) (F G : Space → Space), 0 < τ → AEStronglyMeasurable F volume → AEStronglyMeasurable G volume →
      MemLp (fun x => ‖F x‖ * ‖G x‖) p volume → MemLp (oseenStep τ F G) q volume ∧
      lpNorm (oseenStep τ F G) q volume ≤ C * τ ^ (-(1 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / p.toReal - 1 / q.toReal)) *
          lpNorm (fun x => ‖F x‖ * ‖G x‖) p volume) ∧ (∀ (F G : Velocity) (s h : ℝ) (q : ℝ≥0∞) (b : ℝ → ℝ),
    1 ≤ q → 0 < h → smooth F univ (Icc s (s + h)) → smooth G univ (Icc s (s + h)) →
    IntegrableOn b (Ioo 0 h) volume → (∀ σ ∈ Ioo 0 h, 0 ≤ b σ ∧
      MemLp (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ∧
      lpNorm (oseenStep (h - σ) (F (s + σ)) (G (s + σ))) q volume ≤ b σ) →
    MemLp (duhamelTerm F G s h) q volume ∧ lpNorm (duhamelTerm F G s h) q volume ≤ ∫ σ in Ioo 0 h, b σ)
def DuhamelDifference : Prop := ∀ (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ : ℝ),
    ClassicalFlow u p J → smallMild v a₀ →
    let w := u - v
    (∀ s h : ℝ, 0 < h → Icc s (s + h) ⊆ Ioc (-1) 0 ∩ J → ∀ x : Space, w (s + h) x = heatFlow h (w s) x -
        (duhamelTerm w w s h x + duhamelTerm w v s h x + duhamelTerm v w s h x)) ∧
    (∀ t₁ t₂ : ℝ, t₁ < t₂ → Icc t₁ t₂ ⊆ Ioc (-1) 0 ∩ J → ∃ B : ℝ, 0 ≤ B ∧
        (∀ t ∈ Icc t₁ t₂, ∀ x : Space, ‖u t x‖ ≤ B) ∧ (t₁ < t₂ → ∀ t ∈ Icc t₁ t₂, ∀ x : Space,
          ‖derivWithin (fun τ => u τ x) (Icc t₁ t₂) t‖ ≤ B ∧ ‖derivWithin (fun τ => v τ x) (Icc t₁ t₂) t‖ ≤ B))
def boxTime (t r : ℝ) := Ioo (t-r^2) t
def cylinder (x : Space) (t r : ℝ) := boxTime t r ×ˢ ball x r
def localMass (u : Velocity) (S : Set (ℝ × Space)) := ∫ z in S, ‖u z.1 z.2‖^3
def pMass (p : Pressure) (S : Set (ℝ × Space)) := ∫ z in S, |p z.1 z.2|^(3/2:ℝ)
def JSHolder : Prop := ∃ ε C α : ℝ, 0 < ε ∧ 0 < C ∧ 0 < α ∧ α ≤ 1 ∧
    ∀ (u : Velocity) (p : Pressure), Solution u p univ (Icc (-1) 0) →
    localMass u (cylinder 0 0 1) + pMass p (cylinder 0 0 1) ≤ ε →
    (∀ s ∈ Ioc (-1/4:ℝ) 0, ∀ y ∈ ball (0:Space) (1/2), ‖u s y‖ ≤ C) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1/4 → ∀ s ∈ Icc (-d^2) 0, ∀ y ∈ ball (0:Space) d, ‖u s y - u 0 0‖ ≤ C*d^α
def MomentScaling : Prop := ∀ (x : Space) (t r : ℝ), 0 < r →
    (∀ u : Velocity, localMass (rescale u x t r) (cylinder 0 0 1) = localMass u (cylinder x t r) / r^2) ∧
    (∀ p : Pressure, pMass (rescalePressure p x t r) (cylinder 0 0 1) = pMass p (cylinder x t r) / r^2)
def outerWeight (x : Space) (l : ℝ) (y : Space) :=
  if l ≤ dist y x then (dist y x ^ 4)⁻¹ else 0
def RieszLocalization (D : ℝ) : Prop := (∀ (x : Space) (l : ℝ), 0 < l →
    Integrable (outerWeight x l) ∧ (∫ y, outerWeight x l y) ≤ D/l) ∧
  ∀ (u : Velocity) (p : Pressure) (J : Set ℝ), (J = Icc (-1) 0 ∨ J = Ico (-1) 0) → ClassicalFlow u p J →
    ∀ (x : Space) (t r l : ℝ), 0 < r → 2*r ≤ l → l ≤ 1 → Icc (t-r^2) t ⊆ J →
    ∃ (q : Pressure) (h : ℝ → ℝ), ContDiffOn ℝ ∞ h (Icc (t-r^2) t) ∧
      IntegrableOn (fun z => |q z.1 z.2|^(3/2:ℝ)) (cylinder x t r) ∧
      pMass q (cylinder x t r) ≤ D * localMass u (boxTime t r ×ˢ ball x l) ∧ ∀ s ∈ boxTime t r, ∀ y ∈ ball x r,
        |p s y - h s - q s y| ≤ D*dist y x * ∫ z, outerWeight x l z * ‖u s z‖^2
def slab (s : ℝ) (U : Set Space) := Ioo s 0 ×ˢ U
def MixedHolder (D : ℝ) : Prop := ∀ (s : ℝ), -1 ≤ s → s ≤ 0 → ∀ (c : Space) (U : Set Space),
    MeasurableSet U → U ⊆ ball c 1 → ∀ (F : ℝ × Space → ℝ),
    ContinuousOn F (slab s univ) → (∀ z ∈ slab s U, 0 ≤ F z) →
    IntegrableOn (fun z => F z ^ (10/3:ℝ)) (slab s U) →
    let E (t : ℝ) := (lpNorm (fun y => F (t,y)) 3 (volume.restrict U))^3
    IntegrableOn E (Ioo s 0) ∧ IntegrableOn (fun t => E t^(10/9:ℝ)) (Ioo s 0) ∧
    IntegrableOn (fun z => F z^3) (slab s U) ∧ (∫ z in slab s U, F z^3) = ∫ t in Ioo s 0, E t ∧
    (∫ t in Ioo s 0, E t^(10/9:ℝ)) ≤ D * ∫ z in slab s U, F z^(10/3:ℝ)
def meanSize (u : Space → Space) (k : Site) (R : ℝ) := (R^3)⁻¹ * ∫ y in ball (point k) R, ‖u y‖
def NewtonCurl (C : ℝ) := ∀ (c : Space) (R : ℝ), 0 < R → ∀ f : Space → Space, ContDiffOn ℝ ∞ f (ball c R) →
    IntegrableOn (fun x => ‖f x‖^2) (ball c R) → ∃ V : Space → Space, ContDiffOn ℝ ∞ V (ball c R) ∧
      (∀ y ∈ ball c R, lap V y = -curl f y) ∧ MemLp V 6 volume ∧ lpNorm V 6 volume ≤ C * √(energy f (ball c R))
structure PotentialFacts (C : ℝ) : Prop where
  one : 1 ≤ C
  potential : NewtonCurl C
  vector : ∀ (c : Space) (R : ℝ) (u : Space → Space), ContDiffOn ℝ ∞ u (ball c R) →
    (∀ y ∈ ball c R, divV u y = 0) → ContDiffOn ℝ ∞ (curl u) (ball c R) ∧
    ∀ y ∈ ball c R, lap u y = -curl (curl u) y
  harmonic : ∀ (k : Site) (R : ℝ) (f : Space → Space), 0 < R →
    ContDiffOn ℝ ∞ f (ball (point k) R) → IntegrableOn f (ball (point k) R) →
    (∀ y ∈ ball (point k) R, lap f y = 0) → ∀ y ∈ ball (point k) (R/2), ‖f y‖ ≤ C * meanSize f k R
  six : ∀ (k : Site) (R : ℝ) (f : Space → Space), 1 ≤ R → MemLp f 6 volume →
    meanSize f k R ≤ C * lpNorm f 6 volume
  two : ∀ (k : Site) (R : ℝ) (f : Space → Space), 1 ≤ R → MemLp f 2 volume →
    meanSize f k R ≤ C * √(energy f univ) / R
  three : ∀ (k : Site) (R : ℝ) (f : Space → Space), 1 ≤ R → IntegrableOn (fun y => ‖f y‖^3) (ball (point k) R) →
    ∀ A : ℝ, 0 ≤ A → cubeMass f (ball (point k) R) ≤ A^3 → meanSize f k R ≤ C*A/R
  infinity : ∀ (k : Site) (R : ℝ) (f : Space → Space) (m : ℝ), 1 ≤ R → 0 ≤ m →
    (∀ y ∈ ball (point k) R, ‖f y‖ ≤ m) → meanSize f k R ≤ C*m
  holder : ∀ (c : Space) (S : Set Space), MeasurableSet S → S ⊆ ball c 2 →
    ∀ (f : Space → ℝ) (V : Space → Space) (d : ℝ), 0 ≤ d → MemLp V 6 volume →
    ContinuousOn f S → (∀ y ∈ S, |f y| ≤ ‖V y‖+d) → lpNorm f 3 (volume.restrict S) ≤ C*(lpNorm V 6 volume + d)
structure EpochInputs where
  mild : MildContraction
  testing : IncompressibleEnergyTesting
  sobolev : CriticalFlow.Sobolev3D
  heat : HeatSemigroup3D
  oseen : OseenPropagator3D
  duhamel : DuhamelDifference
  interior : Interior.InteriorInputs
  potential : ∃ D, PotentialFacts D
  holder : ∃ D : ℝ, 1 ≤ D ∧ MixedHolder D
structure GlobalInputs extends EpochInputs where
  scaled : ClassicalScaling
  affine : MomentScaling
  js : JSHolder
  riesz : ∃ D : ℝ, 1 ≤ D ∧ RieszLocalization D
  tao : Tao41
  gaussian : Tao43
  extension : SmoothExtension
  cutoffs : SmoothCutoffs
  vorticity_law : VorticityEquation
end Regular
namespace PressureAnalysis
def divOuter (v w : Space → Space) (y : Space) : Space :=
  WithLp.toLp 2 (fun i => ∑ j : Fin 3, dx (fun z => v z j * w z i) j y)
def outerTensor (v w : Space → Space) (y : Space) (i j : Fin 3) : ℝ := v y i * w y j
def HarmonicRadialMeanValue : Prop := ∀ {Φ : Space → ℝ}, ContDiff ℝ ∞ Φ →
    (∀ z₁ z₂ : Space, ‖z₁‖ = ‖z₂‖ → Φ z₁ = Φ z₂) → (∀ z : Space, z ∉ ball (0 : Space) 1 → Φ z = 0) →
    (∫ z : Space, Φ z) = 1 → ∀ {Ω : Set Space} {h : Space → ℝ} {y : Space} {ρ : ℝ},
      IsOpen Ω → 0 < ρ → closedBall y ρ ⊆ Ω → ContDiffOn ℝ 2 h Ω → (∀ z ∈ Ω, lap h z = 0) →
      h y = ∫ z : Space, ρ⁻¹ ^ 3 * Φ (ρ⁻¹ • (y - z)) * h z
structure CalderonZygmundDoubleRiesz where
  C_CZ : ℝ
  C_CZ_pos : 0 < C_CZ
  op : Set Space → (Space → Fin 3 → Fin 3 → ℝ) → Space → ℝ
  smooth_interior : ∀ {Ω : Set Space} {I : Set ℝ} {x₀ : Space} {ρ : ℝ} {F : ℝ → Space → Fin 3 → Fin 3 → ℝ},
      IsOpen Ω → IsOpen I → 0 < ρ → closedBall x₀ ρ ⊆ Ω → (∀ i j, smooth (fun s y => F s y i j) Ω I) →
      smooth (fun s y => op (ball x₀ ρ) (F s) y) (ball x₀ ρ) I
  lap_eq : ∀ {Ω : Set Space} {x₀ : Space} {ρ : ℝ} {g : Space → Fin 3 → Fin 3 → ℝ},
      IsOpen Ω → 0 < ρ → closedBall x₀ ρ ⊆ Ω → (∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) Ω) → ∀ y ∈ ball x₀ ρ,
        lap (op (ball x₀ ρ) g) y = -∑ i : Fin 3, ∑ j : Fin 3, dx (dx (fun z => g z i j) j) i y
  lp_bound : ∀ (B : Set Space) (g : Space → Fin 3 → Fin 3 → ℝ), MeasurableSet B →
      (∀ i j, AEStronglyMeasurable (fun z => g z i j) (volume.restrict B)) →
      (∀ i j, IntegrableOn (fun z => |g z i j| ^ ((3 : ℝ) / 2)) B volume) →
      Integrable (fun z => |op B g z| ^ ((3 : ℝ) / 2)) volume ∧
        (∫ z, |op B g z| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤ C_CZ * ∑ i : Fin 3, ∑ j : Fin 3,
            (∫ z in B, |g z i j| ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
end PressureAnalysis
namespace LocalHeat
def heatKernel (τ : ℝ) (z : Space) : ℝ := (4 * Real.pi * τ) ^ (-(3 : ℝ) / 2) * Real.exp (- ‖z‖ ^ 2 / (4 * τ))
def heatSemigroup (τ : ℝ) (g : Space → Space) (y : Space) : Space :=
  if 0 < τ then ∫ z : Space, heatKernel τ (y - z) • g z else g y
def heatEvolution (g : Space → Space) (s : ℝ) (y : Space) : Space := heatSemigroup (s + 1) g y
structure HeatSemigroupTextbook (C_heat : ℝ) : Prop where
  C_heat_pos : 0 < C_heat
  evolution_smooth : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g →
    smooth (heatEvolution g) univ (Icc (-1) 0)
  evolution_pde : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ y : Space,
      deriv (fun σ => heatEvolution g σ y) s = lap (heatEvolution g s) y
  evolution_solenoidal : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g →
    (∀ y, divV g y = 0) → ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y : Space, divV (heatEvolution g s) y = 0
  l3_contraction : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ τ : ℝ, 0 ≤ τ →
      Integrable (fun y => ‖heatSemigroup τ g y‖ ^ 3) volume ∧
        cubeMass (heatSemigroup τ g) univ ≤ cubeMass g univ
  l3_to_l6_smoothing : ∀ g : Space → Space, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ τ : ℝ, 0 < τ →
      Integrable (fun y => ‖heatSemigroup τ g y‖ ^ 6) volume ∧ (∫ y : Space, ‖heatSemigroup τ g y‖ ^ 6) ≤
          C_heat ^ 6 * τ ^ (-(3 : ℝ) / 2) * (cubeMass g univ) ^ 2
def SmoothPrimitive : Prop := ∀ (f : Velocity) (Ω : Set Space) (I : Set ℝ),
    IsOpen Ω → IsOpen I → smooth f Ω I → ∀ a b : ℝ, a ≤ b → Icc a b ⊆ I →
      smooth (fun t x => ∫ s in a..t, f s x) Ω (Icc a b)
end LocalHeat
namespace Short
def doubleRieszKernel (i j : Fin 3) (w : Space) : ℝ :=
  (3 * w i * w j - if i = j then ‖w‖ ^ 2 else 0) / (4 * Real.pi * ‖w‖ ^ 5)
structure IsDoubleRieszTransform (T : Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)) : Prop where
  cz_bound : ∃ C : ℝ≥0, ∀ (i j : Fin 3) (f : Space → ℝ), MemLp f (3 / 2 : ℝ≥0∞) volume →
    AEStronglyMeasurable (T i j f) volume ∧
    eLpNorm (T i j f) (3 / 2 : ℝ≥0∞) volume ≤ C * eLpNorm f (3 / 2 : ℝ≥0∞) volume
  map_add : ∀ (i j : Fin 3) (f g : Space → ℝ), MemLp f (3 / 2 : ℝ≥0∞) volume → MemLp g (3 / 2 : ℝ≥0∞) volume →
    ∀ᵐ x ∂volume, T i j (f + g) x = T i j f x + T i j g x
  kernel_off_support : ∀ (i j : Fin 3) (f : Space → ℝ) (Ω : Set Space),
    IsOpen Ω → MemLp f (3 / 2 : ℝ≥0∞) volume → (∀ z ∈ Ω, f z = 0) →
    ∀ᵐ x ∂volume.restrict Ω, T i j f x = ∫ z, doubleRieszKernel i j (x - z) * f z
end Short
namespace Inside
open Regular PressureAnalysis
abbrev RieszOperator := Fin 3 → Fin 3 → (Space → ℝ) → (Space → ℝ)
structure RieszSystem where
  cz : CalderonZygmundDoubleRiesz
  op : RieszOperator
  transform : Short.IsDoubleRieszTransform op
  identifies : ∀ (R : ℝ), 0 < R → ∀ f : Space → Space, ContinuousOn f (closedBall 0 R) → ∀ᵐ x ∂volume,
      cz.op (ball 0 R) (outerTensor f f) x = ∑ i, ∑ j, op i j ((ball 0 R).indicator (fun z => f z i * f z j)) x
def radiusSet (x : Space) (t r l : ℝ) := boxTime t r ×ˢ ball x l
def GoodWindow (R : ℝ) (y : Space) (t r l : ℝ) := 0 < r ∧ 2*r ≤ l ∧ l ≤ 1 ∧ Icc (t-r^2) t ⊆ Icc (-1) 0 ∧
    closedBall y l ⊆ ball 0 R
def LocalRiesz (T : RieszOperator) (D : ℝ) : Prop := ∀ (U : Velocity) (q : Pressure) (A R : ℝ), 0 < R → 0 < A →
    smooth U (ball 0 (2*R)) (Icc (-1) 0) → smooth q (ball 0 (2*R)) (Icc (-1) 0) →
    critical U (ball 0 (2*R)) (Icc (-1) 0) A → (∀ t ∈ Icc (-1:ℝ) 0, ∀ᵐ x ∂volume, q t x = ∑ i, ∑ j, T i j
      ((ball 0 (2*R)).indicator (fun z => U t z i * U t z j)) x) → ∀ y t r l, GoodWindow R y t r l →
      ∃ q₁ : Pressure, IntegrableOn (fun z => |q₁ z.1 z.2|^(3/2:ℝ)) (cylinder y t r) ∧
        pMass q₁ (cylinder y t r) ≤ D*localMass U (radiusSet y t r l) ∧
        ∀ᵐ z ∂volume.restrict (cylinder y t r), |q z.1 z.2 - q₁ z.1 z.2| ≤
          D * A^2 * (∫ w : Space, (Ici (l/2)).indicator (fun d : ℝ => d^(-9:ℝ)) ‖w‖)^(1/3:ℝ)
def BallInterpolation (D : ℝ) : Prop := ∀ V : Velocity, ∀ (y : Space) (s r l M : ℝ), 0 < r → r ≤ l → 0 ≤ M →
    smooth V (closedBall y l) (Icc s (s+r^2)) → (∀ σ ∈ Icc s (s+r^2), energy (V σ) (ball y l) ≤ M) →
    (∫ σ in Icc s (s+r^2), ∫ x in ball y l, gradSq (V σ) x) ≤ M →
    localMass V (radiusSet y (s+r^2) r l) ≤ D*√r*M^(3/2:ℝ)
def bumpAt (y : Space) (l : ℝ) : ContDiffBump y :=
  if hl : 0 < l then ⟨l / 2, l, half_pos hl, half_lt_self hl⟩
  else ⟨1 / 2, 1, half_pos one_pos, half_lt_self one_pos⟩
def spatialKernel (y : Space) (l : ℝ) : Space → ℝ := (bumpAt y l).normed volume
def spatialAverage (v : Space → Space) (y : Space) (l : ℝ) : Space := ∫ x, spatialKernel y l x • v x
structure AverageCalculus : Prop where
  continuous : ∀ {V : Velocity} {Ω : Set Space} {a b : ℝ} {y : Space} {l : ℝ},
    0 < l → closedBall y l ⊆ Ω → smooth V Ω (Icc a b) →
      ContinuousOn (fun t => spatialAverage (V t) y l) (Icc a b)
  test : ∀ {V : Velocity} {Ω : Set Space} {a b t : ℝ} {y : Space} {l : ℝ},
    0 < l → closedBall y l ⊆ Ω → IsOpen Ω → smooth V Ω (Icc a b) → t ∈ Ioo a b →
    ∀ F G H : Space → Space, ContinuousOn F Ω → ContinuousOn G Ω → ContinuousOn H Ω →
    (∀ x ∈ Ω, deriv (fun s => V s x) t = F x - G x - H x) → HasDerivAt (fun s => spatialAverage (V s) y l)
      (spatialAverage F y l - spatialAverage G y l - spatialAverage H y l) t
structure MollifierBounds (C : ℝ) : Prop where
  pos : 0 < C
  second : ∀ {R l : ℝ} {y : Space}, 0 < l → closedBall y l ⊆ ball (0:Space) R →
    ∀ v : Space → Space, ContDiffOn ℝ ∞ v (ball 0 (2*R)) → ContinuousOn (lap v) (ball 0 R) ∧
      ‖spatialAverage (lap v) y l‖ ≤ C/l^3 * (cubeMass v (ball 0 R))^(1/3:ℝ)
  product : ∀ {R l : ℝ} {y : Space}, 0 < l → closedBall y l ⊆ ball (0:Space) R →
    ∀ v : Space → Space, ContDiffOn ℝ ∞ v (ball 0 (2*R)) → ContinuousOn (divOuter v v) (ball 0 R) ∧
      ‖spatialAverage (divOuter v v) y l‖ ≤ C/l^3 * (cubeMass v (ball 0 R))^(2/3:ℝ)
  first : ∀ {R l : ℝ} {y : Space}, 0 < l → closedBall y l ⊆ ball (0:Space) R →
    ∀ p : Space → ℝ, ContDiffOn ℝ ∞ p (ball 0 (2*R)) → ContinuousOn (grad p) (ball 0 R) ∧
      ‖spatialAverage (grad p) y l‖ ≤ C/l^3 * (∫ x in ball 0 R, |p x|^(3/2:ℝ))^(2/3:ℝ)
  translation : ∀ (v : Space → Space) (y : Space) (l : ℝ), 0 < l → l ≤ 1/4 → ContDiffOn ℝ ∞ v (ball y 3) →
    let d := fun x => ‖v x - spatialAverage v x l‖^3
    IntegrableOn d (ball y 1) ∧ (∫ x in ball y 1, d x) ≤ (C*√l*√(∫ x in ball y 2, gradSq v x))^3
structure LocalInputs where
  interior : Interior.InteriorInputs
  riesz : RieszSystem
  kernel : ∃ D, 0 < D ∧ LocalRiesz riesz.op D
  mean : PressureAnalysis.HarmonicRadialMeanValue
  primitive : LocalHeat.SmoothPrimitive
  heat : ∃ C, LocalHeat.HeatSemigroupTextbook C
  interpolation : ∃ D, 0 < D ∧ BallInterpolation D
  js : JiaSverak21
  calculus : AverageCalculus
  averaging : ∃ C, MollifierBounds C
  potential : ∃ B, PotentialFacts B
  tao : Tao41
  gaussian : Tao43
  extension : SmoothExtension
  cutoffs : SmoothCutoffs
  vorticity_law : VorticityEquation
end Inside
namespace OrliczLocal
def HarmonicInteriorEstimate : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space) (R : ℝ), 0 < R → ∀ h : Space → ℝ,
    ContDiffOn ℝ 2 h (ball x₀ R) → (∀ y ∈ ball x₀ R, lap h y = 0) → ∀ y ∈ ball x₀ (R / 2),
      ENNReal.ofReal (|h y| ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal (C * R⁻¹ ^ 3) *
          ∫⁻ z in ball x₀ R, ENNReal.ofReal (|h z| ^ (3 / 2 : ℝ))
def CalderonZygmundRiesz : Prop := ∃ (RieszP : (Space → Space) → Set Space → Space → ℝ) (C_cz C_ker : ℝ),
    0 < C_cz ∧ 0 < C_ker ∧ (∀ (u : Velocity) (Ω : Set Space) (I : Set ℝ), IsOpen Ω → IsOpen I → smooth u Ω I →
      ∀ (x₀ : Space) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
        ContDiffOn ℝ ∞ (fun w : ℝ × Space => RieszP (u w.1) (ball x₀ R) w.2) (I ×ˢ ball x₀ R)) ∧
    (∀ (u : Velocity) (Ω : Set Space) (I : Set ℝ), IsOpen Ω → IsOpen I → smooth u Ω I →
      ∀ (x₀ : Space) (R ρ : ℝ), 0 < ρ → 2 * ρ < R → closedBall x₀ R ⊆ Ω →
        ContDiffOn ℝ ∞ (fun w : ℝ × Space => RieszP (u w.1) (ball x₀ R \ ball x₀ (2 * ρ)) w.2)
          (I ×ˢ ball x₀ (2 * ρ)) ∧ ∀ t ∈ I, ∀ y ∈ ball x₀ (2 * ρ), RieszP (u t) (ball x₀ R) y =
            RieszP (u t) (ball x₀ (2 * ρ)) y + RieszP (u t) (ball x₀ R \ ball x₀ (2 * ρ)) y) ∧
    (∀ (v : Space → Space) (x₀ : Space) (r : ℝ), 0 < r → ContinuousOn v (closedBall x₀ r) →
      (∫⁻ y, ENNReal.ofReal (|RieszP v (ball x₀ r) y| ^ (3 / 2 : ℝ))) ≤
        ENNReal.ofReal C_cz * ∫⁻ y in ball x₀ r, ENNReal.ofReal (‖v y‖ ^ 3)) ∧
    (∀ (v : Space → Space) (x₀ : Space) (R ρ : ℝ), 0 < ρ → 2 * ρ < R → ContinuousOn v (closedBall x₀ R) →
      ∀ y ∈ ball x₀ ρ, ENNReal.ofReal |RieszP v (ball x₀ R \ ball x₀ (2 * ρ)) y -
            RieszP v (ball x₀ R \ ball x₀ (2 * ρ)) x₀| ≤ ENNReal.ofReal (C_ker * ρ) *
            ∫⁻ z in ball x₀ R \ ball x₀ (2 * ρ), ENNReal.ofReal (‖v z‖ ^ 2 * ‖z - x₀‖⁻¹ ^ 4)) ∧
    (∀ (v : Space → Space) (x₀ : Space) (R : ℝ), 0 < R → ContinuousOn v (closedBall x₀ R) →
      ContDiffOn ℝ ∞ v (ball x₀ R) → ∀ y ∈ ball x₀ R, lap (RieszP v (ball x₀ R)) y =
          - ∑ i : Fin 3, ∑ j : Fin 3, dx (dx (fun z => v z i * v z j) j) i y)
end OrliczLocal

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
        ∀ᶠ t in 𝓝[<] T, c * Real.log ((T-t)⁻¹) ≤ cubeMass (u t) B := by sorry
/-- Theorem 5.1 for smooth whole-space classical flow on [0,T], T positive, with
uniform spatial L³ bound A ≥ 2, for all derivative orders, given GlobalInputs. -/
theorem theorem_5_1 (G : Regular.GlobalInputs) : GlobalBound := by sorry
/-- Corollary 5.2, a limit superior for classical flow on [0,T) at finite breakdown
T > 0, given GlobalInputs, bounded mild well-posedness and bounded classical continuation. -/
theorem corollary_5_2 (G : Regular.GlobalInputs) (m : BoundedMildWellPosed)
    (cont : BoundedClassicalContinuation) : GlobalOrlicz := by sorry
/-- Theorem 6.1 for a smooth solution on a neighborhood of the closed larger
cylinder at scale r > 0 with spatial L³ norm at most A ≥ 2 on B(x,4r) from
t−4r² to t. No prescribed pressure bound is used. Assumes LocalInputs. -/
theorem theorem_6_1 (G : Inside.LocalInputs) : LocalBound := by sorry
/-- Corollary 6.2 for smooth locally suitable flows on Ω × (T−τ,T), Ω open, τ positive,
with local energy and dissipation bounds and L^(3/2) pressure through T
on each smaller cylinder. Assumes LocalInputs, double Riesz estimates and
the harmonic interior estimate. -/
theorem corollary_6_2 (G : Inside.LocalInputs) (cz : OrliczLocal.CalderonZygmundRiesz)
    (harm : OrliczLocal.HarmonicInteriorEstimate) : LocalOrlicz := by sorry
/-- Proposition 7.1 and the earlier energy charge at every singular point,
given CountInputs, for every sufficiently small positive threshold.
For classical flow on [0,T), T > 0, the charge and cover use positive radii
strictly below the square root of T. -/
theorem proposition_7_1 (S : Counting.CountInputs) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → SingularCount a ∧ Charge a := by sorry
end CriticalFlow
