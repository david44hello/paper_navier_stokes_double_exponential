-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-- Bounds for the polynomial coefficients of the one-sided weight.
Here u is the squared transverse radius and h' = -p. -/
theorem slab_coefficients {a z u h p : ℝ}
    (ha : 100 ≤ a) (hz : 1 ≤ z) (hz' : z ≤ 40000 * a)
    (hu : 0 ≤ u) (hu' : u ≤ (40000 * a^2)^2)
    (hh : 0 ≤ h) (hh' : h ≤ 2) (hp : 1 ≤ p) (hp' : p ≤ 3) :
    let q : ℝ := 1 / 10000
    let W := a*z + a^2*h
    let F := -a*p*z + 2*q + 4*q/a^2 - (a*h - 2*q*z)^2 - 4*q^2*u/a^4
    let LF := 2*a*z + 2*a^2*h*p - 4*q*a*p*z - 8*q^2 - 16*q^2/a^4
    |F| ≤ 6*W ∧ 1.9*W ≤ LF := by
  dsimp only
  have ha0 : 0 < a := by linarith
  have hz0 : 0 < z := by linarith
  have haz : 100 ≤ a*z := by nlinarith
  have ha2 : 1 ≤ a^2 := by nlinarith
  have ha4 : 1 ≤ a^4 := by nlinarith [show a^4 = (a^2)^2 by ring]
  have ha4' : 0 < a^4 := by positivity
  have hpz : a*p*z ≤ 3 * (a*z) := by
    linarith only [mul_le_mul_of_nonneg_left hp' (mul_nonneg ha0.le hz0.le)]
  have ht : 0 ≤ a^2*h := by positivity
  have hh2 : (a*h)^2 ≤ 2*(a^2*h) := by
    linarith only [mul_le_mul_of_nonneg_left (show h^2 ≤ 2*h by nlinarith) (sq_nonneg a)]
  have hw : (a*h-2*(1/10000)*z)^2 ≤ 4*(a^2*h)+ (1/100)*(a*z) := by
    linarith only [hh2, sq_nonneg (a*h+2*(1/10000)*z),
      mul_le_mul_of_nonneg_left hz' hz0.le, haz]
  have hy : 4*(1/10000)^2*u/a^4 ≤ 64 := by
    rw [div_le_iff₀ ha4']
    linarith only [hu']
  have hy' : 0 ≤ 4*(1/10000)^2*u/a^4 := by positivity
  have hx : 4*(1/10000)/a^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hx' : 0 ≤ 4*(1/10000)/a^2 := by positivity
  have hhx : 16*(1/10000)^2/a^4 ≤ 1 := by
    rw [div_le_iff₀ ha4']
    linarith
  have hpz' : 0 ≤ a*p*z := by positivity
  have hh₁ := mul_le_mul_of_nonneg_left hp ht
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [hpz,hw,hy,hx',haz,ht]
  · linarith only [hx,hpz',hy',sq_nonneg (a*h-2*(1/10000)*z),haz,ht]
  · linarith only [hh₁,hhx,hpz,haz,ht]

/-- The left, right and transverse transition regions of the cutoff have controlled weight. -/
theorem slab_faces {a z u h : ℝ} (ha : 100 ≤ a) (hz : 1 ≤ z)
    (hu : 0 ≤ u) (_hh : 0 ≤ h) (hh' : h ≤ 2) :
    let q : ℝ := 1 / 10000
    let g := a*h*z - q*z^2 - q*u/a^2
    (z ≤ 2 → g ≤ 4*a) ∧ (3*a/q ≤ z → g ≤ 0) ∧
    ((2*a^2/q)^2 ≤ u → g ≤ 0) := by
  dsimp only
  have ha0 : 0 < a := by linarith
  have hz0 : 0 < z := by linarith
  have ht := mul_le_mul_of_nonneg_left hh' (mul_nonneg ha0.le hz0.le)
  have hu' : 0 ≤ 1/10000*u/a^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · intro h
    linarith only [ht, mul_le_mul_of_nonneg_left h ha0.le, hu',sq_nonneg z]
  · intro h
    linarith only [ht,mul_le_mul_of_nonneg_left h hz0.le,hu',sq_nonneg z]
  · intro h
    have h1 : 40000*a^2 ≤ 1/10000*u/a^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h]
    linarith only [ht,h1,sq_nonneg (z-10000*a),sq_nonneg a]

/-- Lower bound for the weight in the observed unit ball. -/
theorem slab_near {a z u h m d : ℝ}
    (ha : 100 ≤ a) (hd : 4 ≤ d) (hm : 0 < m) (hmd : 20 ≤ m*d)
    (hda : d ≤ m*a/4) (hz : d-1 ≤ z) (hz' : z ≤ d+1)
    (hu : u ≤ 1) (hh : m ≤ h) :
    a*m*d/2 ≤ a*h*z - z^2/10000 - u/(10000*a^2) := by
  have ha0 : 0 < a := by linarith
  have hz0 : 0 < z := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg ha0.le hz0.le)
  have h₂ := mul_le_mul_of_nonneg_left hz (mul_nonneg ha0.le hm.le)
  have h₃ := mul_le_mul_of_nonneg_left hda (show 0 ≤ d by linarith)
  have h₄ := mul_le_mul_of_nonneg_left hmd ha0.le
  have h₅ : z^2 ≤ 4*d^2 := by nlinarith
  have h₆ : u / (10000*a^2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₇ := mul_le_mul_of_nonneg_left hd (mul_nonneg ha0.le hm.le)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,ha]

end CriticalFlow
