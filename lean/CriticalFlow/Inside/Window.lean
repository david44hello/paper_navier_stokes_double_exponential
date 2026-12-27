-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Inside.Parameters

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Inside

open Real Propagation

open Regular

/-- Restriction and perturbation of the cubic mass. -/
theorem mass_compare {V U : Velocity} {S : Set (ℝ × Space)}
    (hm : MeasurableSet S) (hv : volume S ≠ ⊤)
    (hi : IntegrableOn (fun z => ‖V z.1 z.2‖^3) S)
    (hj : IntegrableOn (fun z => ‖U z.1 z.2‖^3) S)
    (hb : ∀ z ∈ S, ‖U z.1 z.2 - V z.1 z.2‖ ≤ 1) :
    localMass U S ≤ 4*localMass V S + 4*volume.real S := by
  have h₄ : IntegrableOn (fun _ : ℝ × Space => (4:ℝ)) S := integrableOn_const hv
  calc
    _ ≤ ∫ z in S, 4*‖V z.1 z.2‖^3 + 4 := by
      refine setIntegral_mono_on hj ((hi.const_mul 4).add h₄) hm ?_
      intro z hz
      have ha := norm_sub_norm_le (U z.1 z.2) (V z.1 z.2)
      have h := pow_le_pow_left₀ (norm_nonneg (U z.1 z.2))
        (by linarith [hb z hz] : ‖U z.1 z.2‖ ≤ ‖V z.1 z.2‖ + 1) 3
      nlinarith [mul_nonneg (sq_nonneg (‖V z.1 z.2‖ - 1))
        (by positivity : 0 ≤ ‖V z.1 z.2‖+1)]
    _ = _ := by
      rw [integral_add (hi.const_mul 4) h₄,integral_const_mul,setIntegral_const,smul_eq_mul,
        mul_comm (volume.real S)]
      rfl

def shellCoeff := ((2*Real.pi/3)*2^6)^(1/3:ℝ)

theorem kernel_norm {l : ℝ} (hl : 0 < l) :
    (∫ w : Space, (Ici (l/2)).indicator (fun d : ℝ => d^(-9:ℝ)) ‖w‖)^(1/3:ℝ) =
      shellCoeff/l^2 := by
  rw [(Short.radial_inv_norm_pow_nine_integral (half_pos hl)).2]
  have he : (2*Real.pi/3)*(l/2)^(-6:ℝ) = ((2*Real.pi/3)*2^6)/(l^2)^3 := by
    rw [rpow_neg (by positivity : 0 ≤ l/2)]
    norm_num
    field_simp
    <;> ring
  rw [he,div_rpow (by positivity) (by positivity),← rpow_natCast (l^2) 3,
    ← rpow_mul (sq_nonneg l)]
  norm_num [shellCoeff]

variable {c : Constants} {U : Velocity} {P : Pressure} {A R : ℝ}
    {X t r l : ℝ} {y : Space}

theorem window_mass (f : Flow c U P A R) (s : Scales X r l)
    (w : GoodWindow R y t r l) (hv : ballVolume ≤ X)
    (hsmall : ∀ σ ∈ Icc (-1:ℝ) 0, ∀ z ∈ ball (0:Space) R, ‖f.b σ z‖ ≤ 1)
    (h : localMass U (radiusSet y t r l) ≤ r^2/X^4 ∨
      localMass f.V (radiusSet y t r l) ≤ r^2/X^4) :
    localMass U (radiusSet y t r l) ≤ 8*(r^2/X^4) ∧
    localMass f.V (cylinder y t r) ≤ 8*(r^2/X^4) := by
  obtain ⟨_,_,_,ht,hy⟩ := w
  have hm : MeasurableSet (radiusSet y t r l) := measurableSet_Ioo.prod measurableSet_ball
  have hf := cylinder_finite t y r l
  have hu : IntegrableOn (fun z => ‖U z.1 z.2‖^3) (radiusSet y t r l) :=
    (window_integral ht hy (f.raw.norm.pow 3)).1
  have hV : IntegrableOn (fun z => ‖f.V z.1 z.2‖^3) (radiusSet y t r l) :=
    (window_integral ht hy (f.corr.norm.pow 3)).1
  have hb (z : ℝ × Space) (hz : z ∈ radiusSet y t r l) :
      ‖f.V z.1 z.2 - U z.1 z.2‖ ≤ 1 := by
    rw [f.data.V_def,add_sub_cancel_left]
    exact hsmall _ (ht (Ioo_subset_Icc_self hz.1)) _ (hy (ball_subset_closedBall hz.2))
  have hvol : volume.real (radiusSet y t r l) ≤ r^2/X^4 := by
    unfold radiusSet
    rw [cylinder_volume t y s.lp]
    exact s.volume ballVolume_pos.le hv
  have hmono : localMass f.V (cylinder y t r) ≤ localMass f.V (radiusSet y t r l) :=
    setIntegral_mono_set hV (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall (prod_mono (Subset.refl (boxTime t r))
        (ball_subset_ball (by linarith [s.pos,s.order] : r ≤ l))))
  have hn : 0 ≤ r^2/X^4 := by positivity
  rcases h with h|h
  · have h' := mass_compare hm hf hu hV hb
    constructor <;> linarith
  have h' := mass_compare hm hf hV hu (fun z hz => by rw [norm_sub_rev]; exact hb z hz)
  constructor <;> linarith

end Inside
end CriticalFlow
