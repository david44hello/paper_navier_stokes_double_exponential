-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Appendix.Products
public import CriticalFlow.EpochSmooth

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

namespace Interior

open Real

def Good (f : Scalar) (a t B : ℝ) :=
  ∀ s ∈ Ioo a t, Continuous (f s) ∧ ∀ z, |f s z| ≤ B

def Half (f : Scalar) (a t B : ℝ) :=
  ∀ s ∈ Ioo a t, ∀ y z, |f s y - f s z| ≤ B * ‖y-z‖^(1/2:ℝ)

theorem singular_bound {f : ℝ → ℝ} {a t M p : ℝ} (ha : a < t) (ht : t-a ≤ 1)
    (hm : 0 ≤ M) (hp : -(3/4:ℝ) ≤ p)
    (hf : ∀ s ∈ Ioo a t, |f s| ≤ M*(t-s)^p) :
    |∫ s in Ioo a t, f s| ≤ 4*M := by
  obtain ⟨hi,he⟩ := Regular.integrableOn_sub_rpow_Ioo ha (show -1 < p by linarith)
  have hpos : 0 < p+1 := by linarith
  have hb := rpow_le_one (sub_nonneg.mpr ha.le) ht hpos.le
  rw [← Real.norm_eq_abs]
  apply le_trans (b := ∫ s in Ioo a t, M*(t-s)^p)
  · refine norm_integral_le_of_norm_le (hi.const_mul M)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun s hs => ?_))
    rw [Real.norm_eq_abs]
    exact hf s hs
  rw [integral_const_mul,he,mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ hm
  exact (div_le_iff₀ hpos).mpr (by linarith)

variable {K : Kernel} {C B a t : ℝ} {f : Scalar}
    (hc : 0 < C) (hK : KernelControl K C) (ha : a < t) (ht : t-a ≤ 1)
    (hb : 0 ≤ B) (hf : Good f a t B)

include hc hK ha ht hb hf

theorem pot_bound (x : Space) : |pot K f a t x| ≤ 4*(C*B) := by
  apply singular_bound ha ht (by positivity) (by norm_num : -(3/4:ℝ) ≤ -(1/2:ℝ))
  intro s hs
  obtain ⟨hi,h⟩ := hK.mass (t-s) (sub_pos.mpr hs.2)
  exact (convolution_bound hi (hf s hs).2 x).trans ((mul_le_mul_of_nonneg_right h hb).trans_eq
    (by ring))

theorem pot_difference (hi : TimeRegular K f a t) (x y : Space) :
    |pot K f a t y - pot K f a t x| ≤ 4*(C*B) * ‖y-x‖^(1/2:ℝ) := by
  unfold pot
  rw [← integral_sub (hi y) (hi x), mul_assoc 4]
  apply singular_bound ha ht (by positivity) (le_refl (-(3/4:ℝ)))
  intro s hs
  have hpos := sub_pos.mpr hs.2
  obtain ⟨hu,h⟩ := hf s hs
  exact (convolution_difference (hK.mass _ hpos).1 hu h x y).trans
    ((mul_le_mul_of_nonneg_right (hK.shift _ hpos (y-x)) hb).trans_eq (by ring))

theorem pot_derivative (hh : Half f a t B) (x : Space) (i : Fin 3) :
    |pot (fun τ => dx (K τ) i) f a t x| ≤ 4*(C*B) := by
  apply singular_bound ha ht (by positivity) (le_refl (-(3/4:ℝ)))
  intro s hs
  obtain ⟨hi,hz,hw,hd⟩ := hK.diff (t-s) (sub_pos.mpr hs.2) i
  exact (convolution_cancel hi hz hw (hf s hs).1 (hf s hs).2 (hh s hs) x).trans
    ((mul_le_mul_of_nonneg_right hd hb).trans_eq (by ring))

end Interior
end CriticalFlow
