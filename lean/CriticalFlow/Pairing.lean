-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Square

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Slab

def total (S : ℝ) (f : Pressure) := ∫ t in Icc 0 S, ∫ x, f t x

structure FiniteIntegral (S : ℝ) (f : Pressure) : Prop where
  space : ∀ t, Integrable (f t) volume
  time : IntegrableOn (fun t => ∫ x, f t x) (Icc 0 S) volume

variable {S : ℝ} {f g : Pressure}

theorem finite_of_compact (hf : Continuous (Function.uncurry f))
    (hc : HasCompactSupport (Function.uncurry f)) : FiniteIntegral S f where
  space t := (show Continuous (f t) from hf.comp
    (show Continuous (fun x : Space => (t,x)) by fun_prop)).integrable_of_hasCompactSupport
      (compact_slice hc t)
  time := (hf.integrable_of_hasCompactSupport
    (μ := (volume.restrict (Icc (0:ℝ) S)).prod volume) hc).integral_prod_left

theorem total_mono (hf : FiniteIntegral S f) (hg : FiniteIntegral S g)
    (h : ∀ t ∈ Icc 0 S, ∀ x, f t x ≤ g t x) : total S f ≤ total S g :=
  setIntegral_mono_on hf.time hg.time measurableSet_Icc
    (fun t ht => integral_mono (hf.space t) (hg.space t) (h t ht))

theorem total_mul (S c : ℝ) (f : Pressure) :
    total S (fun t x => c * f t x) = c * total S f := by simp [total,integral_const_mul]

theorem total_add (hf : FiniteIntegral S f) (hg : FiniteIntegral S g) :
    total S (fun t x => f t x + g t x) = total S f + total S g := by
  have h (t : ℝ) := integral_add (hf.space t) (hg.space t)
  unfold total
  simp_rw [h]
  rw [integral_add hf.time hg.time]

theorem total_sub (hf : FiniteIntegral S f) (hg : FiniteIntegral S g) :
    total S (fun t x => f t x - g t x) = total S f - total S g := by
  have h (t : ℝ) := integral_sub (hf.space t) (hg.space t)
  unfold total
  simp_rw [h]
  rw [integral_sub hf.time hg.time]

theorem FiniteIntegral.const_mul (hf : FiniteIntegral S f) (c : ℝ) :
    FiniteIntegral S (fun t x => c * f t x) where
  space t := (hf.space t).const_mul _
  time := by
    simp_rw [integral_const_mul]
    exact hf.time.const_mul _

theorem FiniteIntegral.add (hf : FiniteIntegral S f) (hg : FiniteIntegral S g) :
    FiniteIntegral S (fun t x => f t x + g t x) where
  space t := by simpa only [Pi.add_def] using (hf.space t).add (hg.space t)
  time := by
    simp_rw [fun t => integral_add (hf.space t) (hg.space t)]
    simpa only [Pi.add_def] using hf.time.add hg.time

theorem FiniteIntegral.sub (hf : FiniteIntegral S f) (hg : FiniteIntegral S g) :
    FiniteIntegral S (fun t x => f t x - g t x) where
  space t := by simpa only [Pi.sub_def] using (hf.space t).sub (hg.space t)
  time := by
    simp_rw [fun t => integral_sub (hf.space t) (hg.space t)]
    simpa only [Pi.sub_def] using hf.time.sub hg.time

def principal (w : Velocity) (φ : Pressure) : Pressure :=
  fun t x => (backward (intensity φ) t x / 2 * ‖w t x‖^2 +
    2*hessianPair (φ t) (w t) x) * Real.exp (φ t x)

def residual (w : Velocity) (φ : Pressure) : Pressure :=
  fun t x => ‖backward w t x‖^2 * Real.exp (φ t x)

def squareTerm (w : Velocity) (φ : Pressure) : Pressure :=
  fun t x => squareDensity w φ t x * Real.exp (φ t x)

def flux (w : Velocity) (φ : Pressure) (t : ℝ) :=
  weightedEnergy w φ t + 4*q * ∫ x, weightedSq w φ t x

/-- The weighted commutator plus the weighted square identity. -/
theorem combine (tao : Tao41) {w : Velocity} {φ : Pressure}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry φ))
    (hc : HasCompactSupport (Function.uncurry w)) (hS : 0 < S)
    (hp : FiniteIntegral S (principal w φ)) (hr : FiniteIntegral S (residual w φ))
    (hs : FiniteIntegral S (squareTerm w φ)) :
    total S (fun t x => (commutator w φ t x + 4*q * squareDensity w φ t x) *
      Real.exp (φ t x)) ≤ flux w φ S - flux w φ 0 := by
  have hc' : IsCompact (tsupport (Function.uncurry w)) := hc
  have h := tao w φ hw hg 0 S hS (by
    refine ⟨_,hc'.image (continuous_snd : Continuous (Prod.snd : ℝ × Space → Space)),?_⟩
    intro t _ x hx
    by_contra hwx
    exact hx ⟨(t,x),subset_closure (show (t,x) ∈ Function.support (Function.uncurry w)
      from hwx),rfl⟩)
  change total S (principal w φ) ≤ (1/2 : ℝ) * total S (residual w φ) +
    (weightedEnergy w φ S - weightedEnergy w φ 0) at h
  have hid : total S (squareTerm w φ) =
      (∫ x, weightedSq w φ S x) - ∫ x, weightedSq w φ 0 x := square_identity hw hg hc hS.le
  have heq : (fun t x => (commutator w φ t x + 4*q * squareDensity w φ t x) *
      Real.exp (φ t x)) = fun t x =>
      principal w φ t x - 1/2 * residual w φ t x + 4*q * squareTerm w φ t x := by
    funext t x
    unfold principal residual squareTerm commutator
    ring
  rw [heq,total_add (hp.sub (hr.const_mul (1/2))) (hs.const_mul (4*q)),
    total_sub hp (hr.const_mul (1/2)),total_mul,total_mul,hid]
  unfold flux
  linarith

end Slab
end CriticalFlow
