-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.CountingTheorem
public import CriticalFlow.Epoch.SourceBall

@[expose] public section
noncomputable section

namespace CriticalFlow

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace


namespace Regular

open Real

structure Decomposition (u v : Velocity) (p : Pressure) (J : Set ℝ) (a₀ M : ℝ) : Prop where
  flow : ClassicalFlow u p J
  interval : J = Icc (-1) 0 ∨ J = Ico (-1) 0
  mild : smallMild v a₀
  grad : IntegrableOn (fun z : ℝ × Space => gradSq ((u-v) z.1) z.2)
    (Ioc (-1) 0 ×ˢ univ) volume
  bound : ∀ t ∈ Ioc (-1:ℝ) 0 ∩ J, Integrable (fun y => ‖(u-v) t y‖^2) volume ∧
    energy ((u-v) t) univ + (∫ s in Ioc (-1:ℝ) 0, ∫ y, gradSq ((u-v) s) y) ≤ M

def gradMass (w : Velocity) (s : ℝ) := ∫ x, gradSq (w s) x

def expense (u : Velocity) (k : Site) (b s : ℝ) := (excessNorm (u s) b (unitCube k))^3

lemma gradMass_nn (w : Velocity) (t : ℝ) : 0 ≤ gradMass w t :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Decomposition
variable {u v : Velocity} {p : Pressure} {J : Set ℝ} {a₀ M : ℝ}
    (d : Decomposition u v p J a₀ M)
include d

theorem on_open : Ioo (-1:ℝ) 0 ⊆ J := by
  rcases d.interval with e|e
  · rw [e]; exact Ioo_subset_Icc_self
  · rw [e]; exact Ioo_subset_Ico_self

theorem time_le {s : ℝ} (hs : s ∈ J) : s ≤ 0 := by
  rcases d.interval with e|e
  · rw [e] at hs
    exact hs.2
  · rw [e] at hs
    exact hs.2.le

theorem energy_le {s : ℝ} (hs : s ∈ Ioc (-1:ℝ) 0 ∩ J) :
    Integrable (fun y => ‖(u-v) s y‖^2) volume ∧ energy ((u-v) s) univ ≤ M := by
  obtain ⟨hi,h⟩ := d.bound s hs
  exact ⟨hi,(le_add_of_nonneg_right (show 0 ≤ ∫ t in Ioc (-1:ℝ) 0, gradMass (u-v) t from
    setIntegral_nonneg measurableSet_Ioc fun _ _ => gradMass_nn _ _)).trans h⟩

theorem dissipation_le :
    ∫ s in Ioc (-1:ℝ) 0, gradMass (u-v) s ≤ M := by
  have ht : -(1/2:ℝ) ∈ Ioo (-1:ℝ) 0 := by norm_num
  exact (le_add_of_nonneg_left (energy_univ_nonneg _)).trans
    (d.bound _ ⟨Ioo_subset_Ioc_self ht,d.on_open ht⟩).2

theorem velocity_cont {s : ℝ} (hs : s ∈ Ioc (-1:ℝ) 0) : Continuous (v s) :=
  (contDiff_slice_of_smooth d.mild.1 hs).continuous

theorem remainder_mem {s : ℝ} (hs : s ∈ Ioc (-1:ℝ) 0 ∩ J) :
    MemLp ((u-v) s) 2 volume :=
  (memLp_two_of_integrable_sq
    (((d.flow.continuous_slice hs.2).sub (d.velocity_cont hs.1)).aestronglyMeasurable)
    (d.energy_le hs).1).1

theorem grad_slices {s : ℝ} (hs : -1 ≤ s) :
    IntegrableOn (gradMass (u-v)) (Ioo s 0) ∧
    (∫ t in Ioo s 0, gradMass (u-v) t) ≤ M ∧
    ∀ᵐ t ∂volume.restrict (Ioo s 0), Integrable (gradSq ((u-v) t)) volume := by
  have hsub : Ioo s 0 ⊆ Ioc (-1:ℝ) 0 := fun _ ht => ⟨hs.trans_lt ht.1,ht.2.le⟩
  have hi := integrable_prod_of_integrableOn d.grad
  have hj : IntegrableOn (gradMass (u-v)) (Ioc (-1:ℝ) 0) := hi.integral_prod_left
  exact ⟨hj.mono_set hsub, (setIntegral_mono_set hj (Eventually.of_forall fun _ =>
    gradMass_nn _ _) (Eventually.of_forall hsub)).trans d.dissipation_le,
    ae_mono (Measure.restrict_mono hsub le_rfl)
      ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1⟩

end Decomposition

theorem establish_split (mild : MildContraction) (test : IncompressibleEnergyTesting)
    (sob : CriticalFlow.Sobolev3D) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a C : ℝ, 0 < a ∧ a < a₀ ∧ 1 ≤ C ∧
    ∀ M : ℝ, 2 ≤ M → ∀ (u : Velocity) (p : Pressure) (J : Set ℝ), ClassicalFlow u p J →
    ((J = Icc (-1) 0 ∧ (tailEnergy (u (-1)) a ≤ M ∨ splitEnergy u a₀ M)) ∨
     (J = Ico (-1) 0 ∧ tailEnergy (u (-1)) a ≤ M)) →
    ∃ v, Decomposition u v p J a₀ (C*M) := by
  obtain ⟨e,C,he,hc,H⟩ := mild_splitting_general mild test sob Truncation.C_trunc
    Truncation.C_trunc_pos
  let D := Truncation.C_trunc
  have hd : 0 < D := Truncation.C_trunc_pos
  let a := min (a₀/2) (min (e/D) (a₀/(2*D)))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < a₀ := (min_le_left _ _).trans_lt (half_lt_self ha₀)
  have hDa : D*a ≤ e := by
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hDa' : 2*(D*a) ≤ a₀ := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*D)).mp
      (show a ≤ a₀/(2*D) from (min_le_right _ _).trans (min_le_right _ _))
    linarith
  refine ⟨a,1+2*C,ha,ha',by linarith,?_⟩
  intro M hm u p J hu h
  have hj := h.imp And.left And.left
  have ht : -1 ∈ J := by rcases hj with e'|e' <;> simp [e']
  have hM : 0 ≤ M := by linarith
  have hle : M ≤ (1+2*C)*M := le_mul_of_one_le_left hM (by linarith)
  have hcases : tailEnergy (u (-1)) a ≤ M ∨ (J = Icc (-1) 0 ∧ splitEnergy u a₀ M) :=
    h.elim (fun h' => h'.2.imp_right (fun hs => ⟨h'.1,hs⟩)) (fun h' => Or.inl h'.2)
  rcases hcases with htail | ⟨_,v,hv,hi,hb⟩
  · obtain ⟨v,q,hv,hv',_,_,_,hm',hi,hg,_,_,_,_⟩ :=
      H a a₀ u p J _ ha hDa hDa' hj hu (Counting.truncate_initial hu ht ha)
    have heq : (Ioo (-1:ℝ) 0 ×ˢ (univ:Set Space) : Set (ℝ × Space)) =ᵐ[volume]
        (Ioc (-1:ℝ) 0 ×ˢ (univ:Set Space)) := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub : (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space)) \
            (Ioc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) = ∅ := by
          ext ⟨s, x⟩
          simp only [Set.mem_sdiff, mem_prod, mem_univ, and_true, mem_Ioo, mem_Ioc, mem_empty_iff_false,
            iff_false, not_and]
          intro hs hnot
          exact hnot hs.1 hs.2.le
        simp [hsub]
      · have hsub : (Ioc (-1 : ℝ) 0 ×ˢ (univ : Set Space)) \
            (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set Space)) ⊆ ({(0 : ℝ)} : Set ℝ) ×ˢ (univ : Set Space) := by
          rintro ⟨s, x⟩ ⟨⟨⟨hs1, hs2⟩, _⟩, hnot⟩
          refine ⟨mem_singleton_iff.mpr ?_, trivial⟩
          by_contra hne
          exact hnot ⟨⟨hs1, lt_of_le_of_ne hs2 hne⟩, trivial⟩
        refine measure_mono_null hsub ?_
        rw [Measure.volume_eq_prod ℝ Space, Measure.prod_prod, Real.volume_singleton, zero_mul]
    refine ⟨v,hu,hj,hv',hi.congr_set_ae heq.symm,?_⟩
    intro t ht'
    obtain ⟨hi',_,he'⟩ := hm' t ⟨ht'.2,ht'.1⟩
    have hn : 0 ≤ ∫ s in Ioo (-1:ℝ) t, ∫ y, gradSq ((u-v) s) y :=
      setIntegral_nonneg measurableSet_Ioo (fun _ _ => gradMass_nn _ _)
    have ht₁ := (le_add_of_nonneg_right hn).trans he'
    have hc' := mul_le_mul_of_nonneg_left htail hc.le
    refine ⟨hi',?_⟩
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    linarith only [ht₁,hg,hc',hM,mul_nonneg hc.le hM]
  · exact ⟨v,hu,hj,hv,hi,fun t ht' => ⟨(hb t ht'.1).1,(hb t ht'.1).2.trans hle⟩⟩

end Regular
end CriticalFlow
