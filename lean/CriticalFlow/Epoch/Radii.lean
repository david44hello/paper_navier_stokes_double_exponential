-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Epoch.Cylinder

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

def nearRadius (X : ℝ) := (X^2)⁻¹
def testRadius (X : ℝ) := (X^16)⁻¹
def zoom (X α : ℝ) := X^16 * (X^17)^(1/α)
def markScale (X α : ℝ) := X * zoom X α ^ 5
def massCost (D W : ℝ) := (1+4*D)*(8*(625*W*8)+8*ballVolume)+4*ballVolume

lemma radius_bounds {X : ℝ} (hx : 4 ≤ X) :
    0 < testRadius X ∧ 2*testRadius X ≤ nearRadius X ∧ nearRadius X ≤ 1 ∧
    testRadius X ≤ 1/4 ∧ testRadius X^2 ≤ X⁻¹ := by
  have hp : 0 < X := by linarith
  have hn : 2 ≤ X := by linarith
  unfold nearRadius testRadius
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · field_simp
    linarith [grow hn (by decide : 1 ≤ 14)]
  · exact inv_le_one_of_one_le₀ (by nlinarith)
  · field_simp
    exact hx.trans (grow hn (by decide))
  · rw [inv_pow,← pow_mul]
    exact inv_anti₀ hp (grow hn (by decide))

lemma far_radius {X M D : ℝ} (hx : 4 ≤ X) (hd : 1 ≤ D) (hd' : D ≤ X)
    (hm : 2 ≤ M) (hm' : M ≤ X) :
    D*testRadius X * (2*(D/nearRadius X) + 2*(nearRadius X ^ 4)⁻¹*M) ≤ 1 := by
  have hp : 0 < X := by linarith
  have hD := zero_le_one.trans hd
  have hM : 0 < M := by linarith
  have hn : 2 ≤ X := by linarith
  unfold nearRadius testRadius
  rw [div_inv_eq_mul,inv_pow,inv_inv]
  calc
    _ ≤ X*(X^16)⁻¹*(2*(X*X^2)+2*(X^2)^4*X) := by gcongr
    _ = 2*(X^3+X^9)/X^15 := by field_simp
    _ ≤ 4*X^9/X^15 := by
      exact div_le_div_of_nonneg_right (by linarith [power_grows hn (by decide : 3 ≤ 9)]) (by positivity)
    _ ≤ _ := by field_simp; exact hx.trans (grow hn (by decide))

lemma zoom_bounds {X α : ℝ} (hx : 4 ≤ X) (ha : 0 < α) (ha' : α ≤ 1) :
    1 ≤ zoom X α ∧ 0 < (zoom X α)⁻¹ ∧ (zoom X α)⁻¹ ≤ testRadius X/4 ∧
    ((zoom X α)⁻¹/testRadius X)^α = (X^17)⁻¹ ∧ X ≤ markScale X α := by
  have hp : 0 < X := by linarith
  have hn : 2 ≤ X := by linarith
  have h₁ := grow hn (by decide : 1 ≤ 17)
  have h₂ : 1 ≤ X^16 := one_le_pow₀ (by linarith)
  have h₃ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X^17)
    ((one_le_div ha).mpr ha')
  rw [rpow_one] at h₃
  have h₄ : 4 ≤ (X^17)^(1/α) := by linarith
  have h₅ : 1 ≤ zoom X α := one_le_mul_of_one_le_of_one_le h₂ (by linarith)
  refine ⟨h₅,inv_pos.mpr (by linarith),?_,?_,le_mul_of_one_le_right hp.le (one_le_pow₀ h₅)⟩
  · unfold zoom testRadius
    field_simp
    exact h₄
  · have he : (zoom X α)⁻¹/testRadius X = ((X^17)^(1/α))⁻¹ := by
      unfold zoom testRadius
      field_simp
    rw [he,inv_rpow (by positivity),← rpow_mul (by positivity : 0 ≤ X^17),
      one_div,inv_mul_cancel₀ ha.ne',rpow_one]

lemma scale_cost {X C b α W : ℝ} (hx : 4 ≤ X) (ha : 0 < α) (ha' : α ≤ 1)
    (_hb : 0 < b) (hc : 4*C ≤ b*X) (hw : 625*W*8 < (b/2)^3*ballVolume*X) :
    C*((zoom X α)⁻¹/testRadius X)^α/testRadius X ≤ b/4 ∧
    hitCost W (markScale X α) < (b/2)^3*ballVolume*((zoom X α)⁻¹)^5 := by
  obtain ⟨hz,_,_,he,_⟩ := zoom_bounds hx ha ha'
  have hx' : 0 < X := by linarith
  have hz' : 0 < zoom X α := by linarith
  constructor
  · rw [he, testRadius]
    field_simp
    linarith
  · unfold hitCost markScale
    field_simp
    linarith

theorem scale_mass {X α D W ε : ℝ} (hx : 4 ≤ X) (ha : 0 < α) (ha' : α ≤ 1)
    (hd : 1 ≤ D) (hw : 0 < W) (he : massCost D W ≤ ε*X) :
    let r := testRadius X
    let l := nearRadius X
    let N := markScale X α
    (1+4*D)*(8*hitCost W N + 8*X^3*(r^2*(l^3*ballVolume))) +
      4*(r^2*(r^3*ballVolume)) ≤ ε*r^2 := by
  intro r l N
  have hX : 0 < X := by linarith
  have hX' : 2 ≤ X := by linarith
  have hD := zero_le_one.trans hd
  have hvol := ballVolume_pos
  obtain ⟨hz,_,hz',_,_⟩ := zoom_bounds hx ha ha'
  obtain ⟨hr,_,_,hr',_⟩ := radius_bounds hx
  have hr₁ : r ≤ 1 := by unfold r; linarith
  have hr₂ : r^2 ≤ 1 := pow_le_one₀ hr.le hr₁
  have hz₀ : 0 < zoom X α := by linarith
  have hdz : (zoom X α)⁻¹ ≤ r := by unfold r; linarith
  have h₁ : hitCost W N ≤ (625*W*8)*(r^2/X) := by
    calc
      _ = (625*W*8)*(((zoom X α)⁻¹)^5/X) := by unfold hitCost N markScale; field_simp
      _ ≤ _ := by
        have hu := pow_le_pow_of_le_one hr.le hr₁ (by decide : 2 ≤ 5)
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((pow_le_pow_left₀ (by positivity) hdz 5).trans hu) hX.le) (by positivity)
  have h₂ : 8*X^3*(r^2*(l^3*ballVolume)) ≤ 8*ballVolume*(r^2/X) := by
    calc
      _ = 8*ballVolume*(r^2/X^3) := by unfold l nearRadius; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) hX (grow hX' (by decide))) (by positivity)
  have h₃ : 4*(r^2*(r^3*ballVolume)) ≤ 4*ballVolume*(r^2/X) := by
    have hr₃ : r^3 ≤ X⁻¹ :=
      (pow_le_pow_of_le_one hr.le hr₁ (by decide : 2 ≤ 3)).trans (radius_bounds hx).2.2.2.2
    calc
      _ ≤ 4*(r^2*(X⁻¹*ballVolume)) := by gcongr
      _ = _ := by ring
  have h₄ := add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8)) h₂)
    (by positivity : 0 ≤ 1+4*D)) h₃
  refine h₄.trans ?_
  calc
    _ = massCost D W*(r^2/X) := by unfold massCost; ring
    _ ≤ ε*X*(r^2/X) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by field_simp

end Regular
end CriticalFlow
