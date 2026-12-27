-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import CriticalFlow.Defs

public import CriticalFlow.Definitions

@[expose] public section
noncomputable section

namespace CriticalFlow.Interior

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff RealInnerProductSpace

/-! ## Layer 1: Basis expansion, multi-index partial derivatives, jet bridge, and rescaling -/

lemma space_eq_sum_direction (v : Space) :
    v = ∑ i : Fin 3, (v i) • direction i := by
  ext k
  simp [direction, Pi.single_apply]

lemma abs_coord_le_norm (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hle : (v i) ^ 2 ≤ ∑ j : Fin 3, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using hle

@[simp]
lemma norm_direction (i : Fin 3) : ‖direction i‖ = 1 := by
  simp [direction]

lemma clm_opNorm_le_sum_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Space →L[ℝ] E) :
    ‖T‖ ≤ ∑ i : Fin 3, ‖T (direction i)‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  calc
    ‖T v‖ = ‖T (∑ i : Fin 3, (v i) • direction i)‖ := by rw [← space_eq_sum_direction v]
    _ = ‖∑ i : Fin 3, (v i) • T (direction i)‖ := by simp [map_sum, map_smul]
    _ ≤ ∑ i : Fin 3, ‖(v i) • T (direction i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, |v i| * ‖T (direction i)‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin 3, ‖v‖ * ‖T (direction i)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (abs_coord_le_norm v i) (norm_nonneg _)
    _ = (∑ i : Fin 3, ‖T (direction i)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

lemma multilinear_opNorm_le_of_direction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ {j : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) E) {M : ℝ},
      0 ≤ M →
      (∀ m : Fin j → Fin 3, ‖L (fun r => direction (m r))‖ ≤ M) →
      ‖L‖ ≤ (3 : ℝ) ^ j * M
  | 0, L, M, _, hM => by
      rw [← (continuousMultilinearCurryFin0 ℝ Space E).norm_map L]
      simpa [continuousMultilinearCurryFin0] using hM Fin.elim0
  | j + 1, L, M, hM₀, hM => by
      let T : Space →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin j => Space) E :=
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Space) E L
      have hLT : ‖L‖ = ‖T‖ :=
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Space) E).norm_map L).symm
      rw [hLT]
      have hi : ∀ i : Fin 3, ‖T (direction i)‖ ≤ (3 : ℝ) ^ j * M := by
        intro i
        refine multilinear_opNorm_le_of_direction_le (T (direction i)) hM₀ fun m' => ?_
        have hcons : (fun r : Fin (j + 1) => direction (Fin.cons (α := fun _ => Fin 3) i m' r)) =
            Fin.cons (α := fun _ => Space) (direction i) (fun r => direction (m' r)) := by
          ext r s
          cases r using Fin.cases <;> rfl
        simpa [T, hcons] using hM (Fin.cons (α := fun _ => Fin 3) i m')
      calc
        ‖T‖ ≤ ∑ i : Fin 3, ‖T (direction i)‖ := clm_opNorm_le_sum_direction T
        _ ≤ ∑ _i : Fin 3, (3 : ℝ) ^ j * M := Finset.sum_le_sum fun i _ => hi i
        _ = (3 : ℝ) ^ (j + 1) * M := by simp [pow_succ']; ring

@[simp]
lemma pderivE_nil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space → E) :
    pderivE [] f = f := rfl

@[simp]
lemma pderivE_cons {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (α : List (Fin 3)) (f : Space → E) :
    pderivE (i :: α) f = dx (pderivE α f) i := rfl

lemma eventuallyEq_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    dx f i =ᶠ[𝓝 x] dx g i := by
  filter_upwards [eventually_eventuallyEq_nhds.2 h] with y hy
  simp [dx, hy.fderiv_eq]

lemma eventuallyEq_pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space} (h : f =ᶠ[𝓝 x] g) :
    ∀ α : List (Fin 3), pderivE α f =ᶠ[𝓝 x] pderivE α g
  | [] => h
  | i :: α => eventuallyEq_dx (eventuallyEq_pderivE h α) i

lemma contDiffOn_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {U : Set Space} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin 3) :
    ContDiffOn ℝ ∞ (dx f i) U := by
  have hwithin : ContDiffOn ℝ ∞ (fun x => fderivWithin ℝ f U x (direction i)) U :=
    (contDiffOn_fderivWithin_apply (m := ∞) hf hU.uniqueDiffOn (by simp)).comp
      (contDiffOn_id.prodMk contDiffOn_const) fun x hx => ⟨hx, trivial⟩
  refine hwithin.congr fun x hx => ?_
  rw [dx, fderivWithin_of_isOpen hU hx]

lemma contDiffOn_pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {U : Set Space} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ α : List (Fin 3), ContDiffOn ℝ ∞ (pderivE α f) U
  | [] => hf
  | i :: α => contDiffOn_dx hU (contDiffOn_pderivE hU hf α) i

lemma contDiff_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (dx f i) :=
  contDiffOn_univ.1 (contDiffOn_dx isOpen_univ (contDiffOn_univ.2 hf) i)

lemma contDiff_pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (α : List (Fin 3)) :
    ContDiff ℝ ∞ (pderivE α f) :=
  contDiffOn_univ.1 (contDiffOn_pderivE isOpen_univ (contDiffOn_univ.2 hf) α)

lemma dx_coord_apply {f : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f x)
    (i a : Fin 3) :
    dx (fun y => f y a) i x = dx f i x a := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj a
  have hproj : HasFDerivAt (⇑L) L (f x) := L.hasFDerivAt
  have hcomp : HasFDerivAt (⇑L ∘ f) (L.comp (fderiv ℝ f x)) x :=
    hproj.comp x hf.hasFDerivAt
  change dx (⇑L ∘ f) i x = L (dx f i x)
  rw [dx, hcomp.fderiv]
  rfl

lemma pderivE_coord_apply_of_isOpen {f : Space → Space} {U : Set Space} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (α : List (Fin 3)) {x : Space}, x ∈ U → (a : Fin 3) →
      pderivE α (fun y => f y a) x = pderivE α f x a
  | [], _, _, _ => rfl
  | i :: α, x, hx, a => by
      have hα : ContDiffOn ℝ ∞ (pderivE α f) U := contDiffOn_pderivE hU hf α
      have heq : (fun y => pderivE α (fun z => f z a) y) =ᶠ[𝓝 x] (fun y => pderivE α f y a) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact pderivE_coord_apply_of_isOpen hU hf α hy a
      rw [pderivE_cons, (eventuallyEq_dx heq i).eq_of_nhds]
      have hdiff : DifferentiableAt ℝ (pderivE α f) x :=
        (hα.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact dx_coord_apply hdiff i a

def listOfFin : ∀ {j : ℕ}, (Fin j → Fin 3) → List (Fin 3)
  | 0, _ => []
  | _ + 1, m => m 0 :: listOfFin (Fin.tail m)

@[simp]
lemma length_listOfFin : ∀ {j : ℕ} (m : Fin j → Fin 3), (listOfFin m).length = j
  | 0, _ => rfl
  | j + 1, m => by simp [listOfFin, length_listOfFin (Fin.tail m)]

lemma iteratedFDeriv_direction_eq_pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {U : Set Space} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ {j : ℕ} (m : Fin j → Fin 3) {x : Space}, x ∈ U →
      iteratedFDeriv ℝ j f x (fun r => direction (m r)) = pderivE (listOfFin m) f x
  | 0, m, x, _ => by simp [listOfFin]
  | j + 1, m, x, hx => by
      have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x := by
        have hca : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
        exact (hca.iteratedFDeriv_right (m := ∞) (i := j) (by simp)).differentiableAt (by simp)
      rw [hdiff_iter.iteratedFDeriv_succ_apply_left']
      have heq : (fun y => iteratedFDeriv ℝ j f y (Fin.tail fun r => direction (m r))) =ᶠ[𝓝 x]
          pderivE (listOfFin (Fin.tail m)) f := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact iteratedFDeriv_direction_eq_pderivE hU hf (Fin.tail m) hy
      change fderiv ℝ (fun y => iteratedFDeriv ℝ j f y (Fin.tail fun r => direction (m r))) x
          (direction (m 0)) = dx (pderivE (listOfFin (Fin.tail m)) f) (m 0) x
      rw [heq.fderiv_eq]
      rfl

lemma norm_iteratedFDeriv_le_of_pderivE_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {U : Set Space} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {j : ℕ} {x : Space} (hx : x ∈ U) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ α : List (Fin 3), α.length = j → ‖pderivE α f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (3 : ℝ) ^ j * M := by
  refine multilinear_opNorm_le_of_direction_le (iteratedFDeriv ℝ j f x) hM₀ fun m => ?_
  rw [iteratedFDeriv_direction_eq_pderivE hU hf m hx]
  exact hM (listOfFin m) (length_listOfFin m)

lemma norm_iteratedFDeriv_le_of_coord_pderiv_le
    {f : Space → Space} {U : Set Space} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {j : ℕ} {x : Space} (hx : x ∈ U) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ (a : Fin 3) (α : List (Fin 3)), α.length = j →
      |pderivE α (fun y => f y a) x| ≤ M) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ (3 : ℝ) ^ (j + 1) * M := by
  have hvec : ∀ α : List (Fin 3), α.length = j → ‖pderivE α f x‖ ≤ 3 * M := by
    intro α hlen
    calc
      ‖pderivE α f x‖ = ‖∑ a : Fin 3, (pderivE α f x a) • direction a‖ := by
          rw [← space_eq_sum_direction (pderivE α f x)]
      _ ≤ ∑ a : Fin 3, ‖(pderivE α f x a) • direction a‖ := norm_sum_le _ _
      _ = ∑ a : Fin 3, |pderivE α (fun y => f y a) x| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_smul, Real.norm_eq_abs, norm_direction, mul_one,
            pderivE_coord_apply_of_isOpen hU hf α hx a]
      _ ≤ ∑ _a : Fin 3, M := Finset.sum_le_sum fun a _ => hM a α hlen
      _ = 3 * M := by simp
  calc
    ‖iteratedFDeriv ℝ j f x‖ ≤ (3 : ℝ) ^ j * (3 * M) :=
      norm_iteratedFDeriv_le_of_pderivE_le hU hf hx (by positivity) hvec
    _ = (3 : ℝ) ^ (j + 1) * M := by rw [pow_succ]; ring

/-! ### Leibniz expansion for `pderivE` on scalar products -/

def splits : List (Fin 3) → List (List (Fin 3) × List (Fin 3))
  | [] => [([], [])]
  | i :: α => (splits α).flatMap fun p => [(i :: p.1, p.2), (p.1, i :: p.2)]

lemma length_splits : ∀ α : List (Fin 3), (splits α).length = 2 ^ α.length
  | [] => rfl
  | i :: α => by
      have hmap : ∀ L : List (List (Fin 3) × List (Fin 3)),
          (L.map fun p => ([(i :: p.1, p.2), (p.1, i :: p.2)] :
            List (List (Fin 3) × List (Fin 3))).length).sum = 2 * L.length := by
        intro L
        induction L with
        | nil => rfl
        | cons _ tl ih =>
            rw [List.map_cons, List.sum_cons, ih, List.length_cons]
            dsimp
            omega
      rw [splits, List.length_flatMap, hmap (splits α), length_splits α]
      simp [pow_succ, mul_comm]

lemma mem_splits_length :
    ∀ {α : List (Fin 3)} {p : List (Fin 3) × List (Fin 3)},
      p ∈ splits α → p.1.length + p.2.length = α.length
  | [], p, hp => by
      simp [splits] at hp
      rcases hp with ⟨rfl, rfl⟩
      rfl
  | i :: α, p, hp => by
      simp only [splits, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨q, hq, rfl | rfl⟩
      · have hlen := mem_splits_length hq
        simp only [List.length_cons]
        omega
      · have hlen := mem_splits_length hq
        simp only [List.length_cons]
        omega

lemma dx_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y + g y) i x = dx f i x + dx g i x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) x (direction i) = fderiv ℝ f x (direction i) + fderiv ℝ g x (direction i)
  rw [h]
  rfl

lemma dx_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Space → E} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y - g y) i x = dx f i x - dx g i x := by
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (f - g) x (direction i) = fderiv ℝ f x (direction i) - fderiv ℝ g x (direction i)
  rw [h]
  rfl

lemma dx_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : Space → E) (i : Fin 3) (x : Space) :
    dx (fun y => c • f y) i x = c • dx f i x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (hf.hasFDerivAt.const_smul c).fderiv
    change fderiv ℝ (c • f) x (direction i) = c • fderiv ℝ f x (direction i)
    rw [h]
    rfl
  · by_cases hc : c = 0
    · subst hc; simp [dx]
    · have hcf : ¬ DifferentiableAt ℝ (fun y => c • f y) x := by
        intro h
        have h' : DifferentiableAt ℝ (fun y => c⁻¹ • (c • f y)) x := h.const_smul c⁻¹
        have heq : (fun y => c⁻¹ • (c • f y)) = f := by
          ext y; simp [smul_smul, inv_mul_cancel₀ hc]
        rw [heq] at h'
        exact hf h'
      simp [dx, fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf]

lemma pderivE_const_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : Space → E) :
    ∀ α : List (Fin 3), pderivE α (fun y => c • f y) = fun y => c • pderivE α f y
  | [] => rfl
  | i :: α => by
      ext x
      rw [pderivE_cons, pderivE_const_smul c f α, dx_const_smul, pderivE_cons]

lemma dx_mul {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    dx (fun y => f y * g y) i x = dx f i x * g x + f x * dx g i x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) x (direction i) =
    fderiv ℝ f x (direction i) * g x + f x * fderiv ℝ g x (direction i)
  rw [h]
  simp
  ring

lemma differentiableAt_list_sum :
    ∀ (fs : List (Space → ℝ)) {x : Space},
      (∀ h ∈ fs, DifferentiableAt ℝ h x) →
      DifferentiableAt ℝ (fun y => (fs.map fun h => h y).sum) x
  | [], _, _ => by simp
  | f :: fs, x, hdiff => by
      simp only [List.map_cons, List.sum_cons]
      exact (hdiff f (List.mem_cons_self ..)).add
        (differentiableAt_list_sum fs fun h hh => hdiff h (List.mem_cons_of_mem _ hh))

lemma dx_list_sum :
    ∀ (fs : List (Space → ℝ)) {x : Space},
      (∀ h ∈ fs, DifferentiableAt ℝ h x) → (i : Fin 3) →
      dx (fun y => (fs.map fun h => h y).sum) i x = (fs.map fun h => dx h i x).sum
  | [], _, _, _ => by simp [dx]
  | f :: fs, x, hdiff, i => by
      have hf : DifferentiableAt ℝ f x := hdiff f (List.mem_cons_self ..)
      have hfs : DifferentiableAt ℝ (fun y => (fs.map fun h => h y).sum) x :=
        differentiableAt_list_sum fs fun h hh => hdiff h (List.mem_cons_of_mem _ hh)
      simp only [List.map_cons, List.sum_cons]
      rw [dx_add hf hfs i, dx_list_sum fs (fun h hh => hdiff h (List.mem_cons_of_mem _ hh)) i]

lemma pderivE_mul_of_isOpen {f g : Space → ℝ} {U : Set Space} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ (α : List (Fin 3)) {x : Space}, x ∈ U →
      pderivE α (fun y => f y * g y) x =
        ((splits α).map fun p => pderivE p.1 f x * pderivE p.2 g x).sum
  | [], _, _ => by simp [splits]
  | i :: α, x, hx => by
      have heq : pderivE α (fun y => f y * g y) =ᶠ[𝓝 x]
          fun y => ((splits α).map fun p => pderivE p.1 f y * pderivE p.2 g y).sum := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact pderivE_mul_of_isOpen hU hf hg α hy
      rw [pderivE_cons, (eventuallyEq_dx heq i).eq_of_nhds]
      let fs : List (Space → ℝ) := (splits α).map fun p => fun y => pderivE p.1 f y * pderivE p.2 g y
      have hrew : (fun y => ((splits α).map fun p => pderivE p.1 f y * pderivE p.2 g y).sum) =
          fun y => (fs.map fun h => h y).sum := by
        ext y
        simp only [fs, List.map_map]
        rfl
      rw [hrew, dx_list_sum fs ?_ i]
      · have hsum : ∀ L : List (List (Fin 3) × List (Fin 3)),
            (L.map ((fun h => dx h i x) ∘ fun p : List (Fin 3) × List (Fin 3) =>
              fun y => pderivE p.1 f y * pderivE p.2 g y)).sum =
            ((L.flatMap fun p => [(i :: p.1, p.2), (p.1, i :: p.2)]).map
              fun q => pderivE q.1 f x * pderivE q.2 g x).sum := by
          intro L
          induction L with
          | nil => rfl
          | cons p tl ih =>
              have hp1 : DifferentiableAt ℝ (pderivE p.1 f) x :=
                ((contDiffOn_pderivE hU hf p.1).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
              have hp2 : DifferentiableAt ℝ (pderivE p.2 g) x :=
                ((contDiffOn_pderivE hU hg p.2).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
              simp only [List.map_cons, List.sum_cons, Function.comp_apply,
                List.flatMap_cons, List.map_append, List.sum_append, pderivE_cons]
              rw [dx_mul hp1 hp2 i, ih]
              simp only [List.map_nil, List.sum_nil, add_zero]
        simpa only [fs, List.map_map, splits] using hsum (splits α)
      · intro h hh
        simp only [fs, List.mem_map] at hh
        rcases hh with ⟨p, _, rfl⟩
        have hp1 : DifferentiableAt ℝ (pderivE p.1 f) x :=
          ((contDiffOn_pderivE hU hf p.1).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
        have hp2 : DifferentiableAt ℝ (pderivE p.2 g) x :=
          ((contDiffOn_pderivE hU hg p.2).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
        exact hp1.mul hp2

/-! ### Space-time slice regularity and continuity up to temporal endpoint `t = 0` -/

def dxST {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (ℝ × Space)) (F : ℝ × Space → E) (i : Fin 3) (z : ℝ × Space) : E :=
  fderivWithin ℝ F S z (0, direction i)

def pderivST {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (ℝ × Space)) : List (Fin 3) → (ℝ × Space → E) → ℝ × Space → E
  | [], F => F
  | i :: α, F => dxST S (pderivST S α F) i

lemma contDiffOn_dxST {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × Space)} (hS : UniqueDiffOn ℝ S)
    {F : ℝ × Space → E} (hF : ContDiffOn ℝ ∞ F S) (i : Fin 3) :
    ContDiffOn ℝ ∞ (dxST S F i) S := by
  unfold dxST
  exact (contDiffOn_fderivWithin_apply (m := ∞) hF hS (by simp)).comp
    (contDiffOn_id.prodMk contDiffOn_const) fun z hz => ⟨hz, trivial⟩

lemma contDiffOn_pderivST {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × Space)} (hS : UniqueDiffOn ℝ S)
    {F : ℝ × Space → E} (hF : ContDiffOn ℝ ∞ F S) :
    ∀ α : List (Fin 3), ContDiffOn ℝ ∞ (pderivST S α F) S
  | [] => hF
  | i :: α => contDiffOn_dxST hS (contDiffOn_pderivST hS hF α) i

lemma pderivE_slice_eq_pderivST {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} {Ω : Set Space} (hI : UniqueDiffOn ℝ I) (hΩ : IsOpen Ω)
    {F : ℝ × Space → E} (hF : ContDiffOn ℝ ∞ F (I ×ˢ Ω)) :
    ∀ (α : List (Fin 3)) {s : ℝ} (_hs : s ∈ I) {y : Space} (_hy : y ∈ Ω),
      pderivE α (fun y' => F (s, y')) y = pderivST (I ×ˢ Ω) α F (s, y)
  | [], _, _, _, _ => rfl
  | i :: α, s, hs, y, hy => by
      have hS : UniqueDiffOn ℝ (I ×ˢ Ω) := hI.prod hΩ.uniqueDiffOn
      have hG : ContDiffOn ℝ ∞ (pderivST (I ×ˢ Ω) α F) (I ×ˢ Ω) :=
        contDiffOn_pderivST hS hF α
      have heq : pderivE α (fun y' => F (s, y')) =ᶠ[𝓝 y]
          fun y' => pderivST (I ×ˢ Ω) α F (s, y') := by
        filter_upwards [hΩ.mem_nhds hy] with y' hy'
        exact pderivE_slice_eq_pderivST hI hΩ hF α hs hy'
      rw [pderivE_cons, (eventuallyEq_dx heq i).eq_of_nhds]
      have hGdiff : DifferentiableWithinAt ℝ (pderivST (I ×ˢ Ω) α F) (I ×ˢ Ω) (s, y) :=
        (hG (s, y) ⟨hs, hy⟩).differentiableWithinAt (by simp)
      have hfw : HasFDerivWithinAt (pderivST (I ×ˢ Ω) α F)
          (fderivWithin ℝ (pderivST (I ×ˢ Ω) α F) (I ×ˢ Ω) (s, y)) (I ×ˢ Ω) (s, y) :=
        hGdiff.hasFDerivWithinAt
      have hι : HasFDerivWithinAt (fun y' : Space => (s, y'))
          (ContinuousLinearMap.inr ℝ ℝ Space) Ω y :=
        ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
      have hmaps : MapsTo (fun y' : Space => (s, y')) Ω (I ×ˢ Ω) := fun y' hy' => ⟨hs, hy'⟩
      have hcomp : HasFDerivWithinAt (fun y' : Space => pderivST (I ×ˢ Ω) α F (s, y'))
          ((fderivWithin ℝ (pderivST (I ×ˢ Ω) α F) (I ×ˢ Ω) (s, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space)) Ω y :=
        hfw.comp y hι hmaps
      have hfat : HasFDerivAt (fun y' : Space => pderivST (I ×ˢ Ω) α F (s, y'))
          ((fderivWithin ℝ (pderivST (I ×ˢ Ω) α F) (I ×ˢ Ω) (s, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
        hcomp.hasFDerivAt (hΩ.mem_nhds hy)
      simp [dx, dxST, pderivST, hfat.fderiv]

lemma smooth_slice_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Space → E} {Ω : Set Space} {I : Set ℝ} (hv : smooth v Ω I)
    {s : ℝ} (hs : s ∈ I) :
    ContDiffOn ℝ ∞ (v s) Ω := by
  have hι : ContDiffOn ℝ ∞ (fun y : Space => (s, y)) Ω :=
    contDiffOn_const.prodMk contDiffOn_id
  exact hv.comp hι fun y hy => ⟨hs, hy⟩

lemma pderivE_le_Ioc_of_Ioo {u : Velocity} (hu : smooth u (ball 0 1) (Ioc (-1) 0))
    {α : List (Fin 3)} {M : ℝ}
    (hbound : ∀ s ∈ Ioo (-(1 / 2 : ℝ) ^ 2) 0, ∀ y ∈ ball (0 : Space) (1 / 2),
      ‖pderivE α (u s) y‖ ≤ M) :
    ∀ s ∈ Ioc (-(1 / 2 : ℝ) ^ 2) 0, ∀ y ∈ ball (0 : Space) (1 / 2),
      ‖pderivE α (u s) y‖ ≤ M := by
  intro s hs y hy
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hy1 : y ∈ ball (0 : Space) 1 :=
      ball_subset_ball (by norm_num) hy
    have hS : UniqueDiffOn ℝ (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) :=
      (uniqueDiffOn_Ioc (-1) 0).prod isOpen_ball.uniqueDiffOn
    have hcontST : ContinuousOn (fun z => ‖pderivST (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) α
        (Function.uncurry u) z‖) (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) :=
      (contDiffOn_pderivST hS hu α).continuousOn.norm
    have hcont_s : ContinuousOn (fun s' : ℝ =>
        ‖pderivST (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) α (Function.uncurry u) (s', y)‖)
        (Ioc (-1 : ℝ) 0) :=
      hcontST.comp (continuousOn_id.prodMk continuousOn_const) fun s' hs' => ⟨hs', hy1⟩
    have hmem0 : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by norm_num
    have hwithin : ContinuousWithinAt (fun s' : ℝ =>
        ‖pderivST (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) α (Function.uncurry u) (s', y)‖)
        (Ioo (-(1 / 2 : ℝ) ^ 2) 0) 0 :=
      (hcont_s 0 hmem0).mono fun s' hs' => ⟨by linarith [hs'.1], hs'.2.le⟩
    have hne : (𝓝[Ioo (-(1 / 2 : ℝ) ^ 2) 0] (0 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      norm_num
    have hev : ∀ᶠ s' in 𝓝[Ioo (-(1 / 2 : ℝ) ^ 2) 0] (0 : ℝ),
        ‖pderivST (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1) α (Function.uncurry u) (s', y)‖ ≤ M := by
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      have hs'1 : s' ∈ Ioc (-1 : ℝ) 0 := ⟨by linarith [hs'.1], hs'.2.le⟩
      rw [← pderivE_slice_eq_pderivST (uniqueDiffOn_Ioc (-1) 0) isOpen_ball hu α hs'1 hy1]
      exact hbound s' hs' y hy
    have hle0 := le_of_tendsto hwithin hev
    dsimp only at hle0
    rwa [← pderivE_slice_eq_pderivST (uniqueDiffOn_Ioc (-1) 0) isOpen_ball hu α hmem0 hy1] at hle0
  · exact hbound s ⟨hs.1, hlt⟩ y hy

/-! ### Parabolic rescaling to unit cylinder `Q₁ = ball 0 1 × Ioc (-1) 0` -/

def rescaleU (u : Velocity) (x₀ : Space) (t₀ r : ℝ) : Velocity :=
  fun s y => r • u (t₀ + r ^ 2 * s) (x₀ + r • y)

def rescaleP (p : Pressure) (x₀ : Space) (t₀ r : ℝ) : Pressure :=
  fun s y => r ^ 2 * p (t₀ + r ^ 2 * s) (x₀ + r • y)

lemma mem_ball_rescale (x₀ : Space) {y : Space} {r R : ℝ} (hr : 0 < r)
    (hy : y ∈ ball (0 : Space) R) :
    x₀ + r • y ∈ ball x₀ (r * R) := by
  rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [mem_ball, dist_zero_right] at hy
  exact mul_lt_mul_of_pos_left hy hr

lemma fderiv_comp_translate_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} {x₀ y : Space} {r : ℝ} (hg : DifferentiableAt ℝ g (x₀ + r • y)) :
    fderiv ℝ (fun z => g (x₀ + r • z)) y = r • fderiv ℝ g (x₀ + r • y) := by
  have haff : HasFDerivAt (fun z : Space => x₀ + r • z)
      (r • ContinuousLinearMap.id ℝ Space) y := by
    simpa using (hasFDerivAt_id y).const_smul r |>.const_add x₀
  have hcomp : HasFDerivAt (g ∘ fun z => x₀ + r • z)
      ((fderiv ℝ g (x₀ + r • y)).comp (r • ContinuousLinearMap.id ℝ Space)) y :=
    hg.hasFDerivAt.comp y haff
  change fderiv ℝ (g ∘ fun z => x₀ + r • z) y = r • fderiv ℝ g (x₀ + r • y)
  rw [hcomp.fderiv]
  ext v
  simp

lemma dx_comp_translate_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} {x₀ y : Space} {r : ℝ} (hg : DifferentiableAt ℝ g (x₀ + r • y)) (i : Fin 3) :
    dx (fun z => g (x₀ + r • z)) i y = r • dx g i (x₀ + r • y) := by
  simp [dx, fderiv_comp_translate_smul hg]

lemma pderivE_rescaleU {u : Velocity} {x₀ : Space} {t₀ r : ℝ} (hr : 0 < r)
    (hu : smooth u (ball x₀ r) (Ioc (t₀ - r ^ 2) t₀))
    {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0) :
    ∀ (α : List (Fin 3)) {y : Space}, y ∈ ball (0 : Space) 1 →
      pderivE α (rescaleU u x₀ t₀ r s) y =
        (r ^ (α.length + 1)) • pderivE α (u (t₀ + r ^ 2 * s)) (x₀ + r • y)
  | [], y, _ => by simp [rescaleU]
  | i :: α, y, hy => by
      have ht' : t₀ + r ^ 2 * s ∈ Ioc (t₀ - r ^ 2) t₀ := by
        constructor
        · nlinarith [hs.1, sq_pos_of_pos hr]
        · nlinarith [hs.2, sq_pos_of_pos hr]
      have hslice : ContDiffOn ℝ ∞ (u (t₀ + r ^ 2 * s)) (ball x₀ r) :=
        smooth_slice_contDiffOn hu ht'
      have heq : pderivE α (rescaleU u x₀ t₀ r s) =ᶠ[𝓝 y]
          fun z => (r ^ (α.length + 1)) • pderivE α (u (t₀ + r ^ 2 * s)) (x₀ + r • z) := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        exact pderivE_rescaleU hr hu hs α hz
      rw [pderivE_cons, (eventuallyEq_dx heq i).eq_of_nhds, dx_const_smul]
      have hy' : x₀ + r • y ∈ ball x₀ r := by
        simpa using mem_ball_rescale x₀ hr hy
      have hdiff : DifferentiableAt ℝ (pderivE α (u (t₀ + r ^ 2 * s))) (x₀ + r • y) :=
        ((contDiffOn_pderivE isOpen_ball hslice α).contDiffAt
          (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
      rw [dx_comp_translate_smul hdiff i, pderivE_cons, smul_smul]
      simp [pow_succ, mul_comm]

lemma solution_rescale {u : Velocity} {p : Pressure} {x₀ : Space} {t₀ r : ℝ} (hr : 0 < r)
    (hsol : Solution u p (ball x₀ r) (Ioc (t₀ - r ^ 2) t₀)) :
    Solution (rescaleU u x₀ t₀ r) (rescaleP p x₀ t₀ r) (ball 0 1) (Ioc (-1) 0) := by
  have hΦ_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => (t₀ + r ^ 2 * z.1, x₀ + r • z.2)) := by
    have h1 : ContDiff ℝ ∞ (fun z : ℝ × Space => t₀ + r ^ 2 * z.1) :=
      contDiff_const.add (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × Space => x₀ + r • z.2) :=
      contDiff_const.add ((contDiff_const (c := r)).smul contDiff_snd)
    exact h1.prodMk h2
  have hΦ_maps : MapsTo (fun z : ℝ × Space => (t₀ + r ^ 2 * z.1, x₀ + r • z.2))
      (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1)
      (Ioc (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine ⟨⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩, ?_⟩
    simpa using mem_ball_rescale x₀ hr hy
  refine
    { velocity := ?_
      pressure := ?_
      solenoidal := ?_
      momentum := ?_ }
  · change ContDiffOn ℝ ∞ ((fun v : Space => r • v) ∘ Function.uncurry u ∘
        (fun z : ℝ × Space => (t₀ + r ^ 2 * z.1, x₀ + r • z.2)))
        (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1)
    exact ((contDiff_const (c := r)).smul contDiff_id).contDiffOn.comp
      (hsol.velocity.comp hΦ_smooth.contDiffOn hΦ_maps) (mapsTo_univ _ _)
  · change ContDiffOn ℝ ∞ ((fun q : ℝ => r ^ 2 * q) ∘ Function.uncurry p ∘
        (fun z : ℝ × Space => (t₀ + r ^ 2 * z.1, x₀ + r • z.2)))
        (Ioc (-1 : ℝ) 0 ×ˢ ball (0 : Space) 1)
    exact (contDiff_const.mul contDiff_id).contDiffOn.comp
      (hsol.pressure.comp hΦ_smooth.contDiffOn hΦ_maps) (mapsTo_univ _ _)
  · intro s hs y hy
    have ht' : t₀ + r ^ 2 * s ∈ Ioc (t₀ - r ^ 2) t₀ :=
      ⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩
    have hy' : x₀ + r • y ∈ ball x₀ r := by simpa using mem_ball_rescale x₀ hr hy
    have hdiff : DifferentiableAt ℝ (u (t₀ + r ^ 2 * s)) (x₀ + r • y) :=
      ((smooth_slice_contDiffOn hsol.velocity ht').contDiffAt
        (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
    unfold divV
    have hterm : ∀ i : Fin 3, dx (rescaleU u x₀ t₀ r s) i y i =
        r ^ 2 * dx (u (t₀ + r ^ 2 * s)) i (x₀ + r • y) i := by
      intro i
      change dx (fun z => r • u (t₀ + r ^ 2 * s) (x₀ + r • z)) i y i = _
      rw [dx_const_smul, dx_comp_translate_smul hdiff i]
      simp [sq, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    have hsol0 := hsol.solenoidal (t₀ + r ^ 2 * s) ht' (x₀ + r • y) hy'
    unfold divV at hsol0
    rw [hsol0, mul_zero]
  · intro s hs y hy
    rw [interior_Ioc] at hs
    have ht'_oo : t₀ + r ^ 2 * s ∈ Ioo (t₀ - r ^ 2) t₀ :=
      ⟨by nlinarith [hs.1, sq_pos_of_pos hr], by nlinarith [hs.2, sq_pos_of_pos hr]⟩
    have ht'_int : t₀ + r ^ 2 * s ∈ interior (Ioc (t₀ - r ^ 2) t₀) := by
      rwa [interior_Ioc]
    have ht'_oc : t₀ + r ^ 2 * s ∈ Ioc (t₀ - r ^ 2) t₀ := Ioo_subset_Ioc_self ht'_oo
    have hy' : x₀ + r • y ∈ ball x₀ r := by simpa using mem_ball_rescale x₀ hr hy
    set t' := t₀ + r ^ 2 * s
    set y' := x₀ + r • y
    have hu_slice : ContDiffOn ℝ ∞ (u t') (ball x₀ r) := smooth_slice_contDiffOn hsol.velocity ht'_oc
    have hp_slice : ContDiffOn ℝ ∞ (p t') (ball x₀ r) := smooth_slice_contDiffOn hsol.pressure ht'_oc
    have hu_diff : DifferentiableAt ℝ (u t') y' :=
      (hu_slice.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
    have hp_diff : DifferentiableAt ℝ (p t') y' :=
      (hp_slice.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by simp)
    have hu_t_cont : ContDiffAt ℝ ∞ (fun τ : ℝ => u τ y') t' := by
      have hιt : ContDiff ℝ ∞ (fun τ : ℝ => (τ, y')) := contDiff_id.prodMk contDiff_const
      have hmem : (t', y') ∈ Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r := ⟨ht'_oo, hy'⟩
      have hopen : IsOpen (Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) := isOpen_Ioo.prod isOpen_ball
      have hu_open : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioo (t₀ - r ^ 2) t₀ ×ˢ ball x₀ r) :=
        hsol.velocity.mono (prod_mono Ioo_subset_Ioc_self Subset.rfl)
      exact (hu_open.contDiffAt (hopen.mem_nhds hmem)).comp t' hιt.contDiffAt
    have h_dt : deriv (fun s' => rescaleU u x₀ t₀ r s' y) s =
        (r ^ 3) • deriv (fun τ => u τ y') t' := by
      have h1 : HasDerivAt (fun τ : ℝ => t₀ + r ^ 2 * τ) (r ^ 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (r ^ 2)).const_add t₀
      have h2 : HasDerivAt (fun τ : ℝ => u τ y') (deriv (fun τ => u τ y') t') t' :=
        (hu_t_cont.differentiableAt (by simp)).hasDerivAt
      have h3 := (h2.scomp s h1).const_smul r
      have hfun : r • ((fun τ => u τ y') ∘ fun τ => t₀ + r ^ 2 * τ) =
          (fun s' => rescaleU u x₀ t₀ r s' y) := rfl
      rw [← hfun, h3.deriv, smul_smul]
      congr 1; ring
    have h_nl : fderiv ℝ (rescaleU u x₀ t₀ r s) y (rescaleU u x₀ t₀ r s y) =
        (r ^ 3) • fderiv ℝ (u t') y' (u t' y') := by
      have hf1 : fderiv ℝ (rescaleU u x₀ t₀ r s) y = (r ^ 2) • fderiv ℝ (u t') y' := by
        change fderiv ℝ (r • fun z => u t' (x₀ + r • z)) y = _
        have hcomp : DifferentiableAt ℝ (fun z => u t' (x₀ + r • z)) y := by
          have haff : DifferentiableAt ℝ (fun z : Space => x₀ + r • z) y :=
            ((differentiableAt_id.const_smul r).const_add x₀)
          exact hu_diff.comp y haff
        rw [fderiv_const_smul hcomp, fderiv_comp_translate_smul hu_diff, smul_smul, sq]
      rw [hf1]
      simp [rescaleU, t', y', map_smul, smul_smul]
      congr 1; ring
    have h_lap : lap (rescaleU u x₀ t₀ r s) y = (r ^ 3) • lap (u t') y' := by
      unfold lap
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq := pderivE_rescaleU hr hsol.velocity ⟨hs.1, hs.2.le⟩ [i, i] hy
      simpa [pderivE] using heq
    have h_grad : grad (rescaleP p x₀ t₀ r s) y = (r ^ 3) • grad (p t') y' := by
      ext i
      unfold grad rescaleP
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hdxp : dx (fun z => r ^ 2 * p t' (x₀ + r • z)) i y = r ^ 3 * dx (p t') i y' := by
        change dx (fun z => (r ^ 2) • p t' (x₀ + r • z)) i y = _
        rw [dx_const_smul, dx_comp_translate_smul hp_diff i]
        simp only [smul_eq_mul]; ring
      exact hdxp
    rw [h_dt, h_nl, h_lap, h_grad, ← smul_add, ← smul_sub, hsol.momentum t' ht'_int y' hy']

/-! ## Layer 2: 3D integration by parts, Gaussian heat kernel, and Oseen kernel estimates -/

/-! ### 2.1. Coordinate decomposition and 3D integration by parts on `Space` -/

lemma mp_toLp_space : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm

lemma integrable_space_prod {φ : Fin 3 → ℝ → ℝ} (hφ : ∀ j, Integrable (φ j)) :
    Integrable (fun z : Space => ∏ j : Fin 3, φ j (z j)) := by
  have hpi : Integrable (fun v : Fin 3 → ℝ => ∏ j : Fin 3, φ j (v j)) :=
    MeasureTheory.Integrable.fintype_prod hφ
  rwa [← mp_toLp_space.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]

lemma integral_space_prod (φ : Fin 3 → ℝ → ℝ) :
    ∫ z : Space, ∏ j : Fin 3, φ j (z j) = ∏ j : Fin 3, ∫ u : ℝ, φ j u := by
  rw [← mp_toLp_space.integral_comp']
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod φ

def coordEquiv (i : Fin 3) : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Space :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma mp_coordEquiv (i : Fin 3) : MeasurePreserving (coordEquiv i) :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm).trans mp_toLp_space

lemma coordEquiv_eq_add_smul (i : Fin 3) (t : ℝ) (w : Fin 2 → ℝ) :
    coordEquiv i (t, w) = coordEquiv i (0, w) + t • direction i := by
  ext j
  change (i.insertNth t w : Fin 3 → ℝ) j =
    (i.insertNth 0 w : Fin 3 → ℝ) j + t * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
  rcases eq_or_ne j i with rfl | hne
  · simp
  · rcases Fin.exists_succAbove_eq hne with ⟨k, hkj⟩
    have hk : i.succAbove k ≠ i := Fin.succAbove_ne i k
    rw [← hkj]
    simp [Pi.single_eq_of_ne hk]

lemma hasDerivAt_comp_coordEquiv {f : Space → ℝ} (hf : Differentiable ℝ f)
    (i : Fin 3) (w : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (coordEquiv i (s, w))) (dx f i (coordEquiv i (t, w))) t := by
  have hline : HasDerivAt (fun s : ℝ => coordEquiv i (0, w) + s • direction i) (direction i) t := by
    simpa using ((hasDerivAt_id t).smul_const (direction i)).const_add (coordEquiv i (0, w))
  have heq : (fun s : ℝ => f (coordEquiv i (s, w))) =
      f ∘ fun s : ℝ => coordEquiv i (0, w) + s • direction i := by
    ext s; rw [Function.comp_apply, ← coordEquiv_eq_add_smul]
  rw [heq]
  have hcomp := (hf (coordEquiv i (0, w) + t • direction i)).hasFDerivAt.comp_hasDerivAt t hline
  simpa [dx, ← coordEquiv_eq_add_smul] using hcomp

lemma integral_dx_eq_zero {f : Space → ℝ} (hf : Differentiable ℝ f)
    (hf_int : Integrable f) (i : Fin 3) (hdx_int : Integrable (dx f i)) :
    ∫ x : Space, dx f i x = 0 := by
  rw [← (mp_coordEquiv i).integral_comp']
  have hf_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (coordEquiv i p))
      (volume.prod volume) :=
    ((mp_coordEquiv i).integrable_comp_emb (coordEquiv i).measurableEmbedding).2 hf_int
  have hdx_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => dx f i (coordEquiv i p))
      (volume.prod volume) :=
    ((mp_coordEquiv i).integrable_comp_emb (coordEquiv i).measurableEmbedding).2 hdx_int
  change ∫ p : ℝ × (Fin 2 → ℝ), dx f i (coordEquiv i p) ∂(volume.prod volume) = 0
  rw [integral_prod_symm _ hdx_prod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf_prod.prod_left_ae, hdx_prod.prod_left_ae] with w hfw hdxw
  exact integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_comp_coordEquiv hf i w) hdxw hfw

lemma integral_dx_mul_eq_neg {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3)
    (hfg : Integrable (fun x => f x * g x))
    (hdfg : Integrable (fun x => dx f i x * g x))
    (hfdg : Integrable (fun x => f x * dx g i x)) :
    ∫ x : Space, dx f i x * g x = - ∫ x : Space, f x * dx g i x := by
  have hprod_diff : Differentiable ℝ (fun x => f x * g x) := fun x => (hf x).mul (hg x)
  have hdx_prod : dx (fun x => f x * g x) i = fun x => dx f i x * g x + f x * dx g i x := by
    ext x; exact dx_mul (hf x) (hg x) i
  have hzero : ∫ x : Space, dx (fun y => f y * g y) i x = 0 := by
    refine integral_dx_eq_zero hprod_diff hfg i ?_
    rw [hdx_prod]
    exact hdfg.add hfdg
  rw [hdx_prod, integral_add hdfg hfdg] at hzero
  linarith

lemma hasCompactSupport_dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (hg : HasCompactSupport g) (i : Fin 3) :
    HasCompactSupport (dx g i) := by
  refine hg.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [notMem_tsupport_iff_eventuallyEq] at hnot
  have hdx0 : dx g i x = dx (0 : Space → E) i x := (eventuallyEq_dx hnot i).eq_of_nhds
  simp [dx] at hdx0
  exact hx hdx0

lemma hasCompactSupport_pderivE {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (hg : HasCompactSupport g) :
    ∀ α : List (Fin 3), HasCompactSupport (pderivE α g)
  | [] => hg
  | i :: α => hasCompactSupport_dx (hasCompactSupport_pderivE hg α) i

lemma integral_dx_mul_of_hasCompactSupport {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g) (i : Fin 3) :
    ∫ x : Space, dx f i x * g x = - ∫ x : Space, f x * dx g i x := by
  have hdf : ContDiff ℝ ∞ (dx f i) := contDiff_dx hf i
  have hdg : ContDiff ℝ ∞ (dx g i) := contDiff_dx hg i
  have hdgsupp : HasCompactSupport (dx g i) := hasCompactSupport_dx hgsupp i
  exact integral_dx_mul_eq_neg
    (hf.differentiable (by simp))
    (hg.differentiable (by simp))
    i
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgsupp.mul_left)
    ((hdf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgsupp.mul_left)
    ((hf.continuous.mul hdg.continuous).integrable_of_hasCompactSupport hdgsupp.mul_left)

lemma dx_comm_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {x : Space} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    dx (dx f j) i x = dx (dx f i) j x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let ev (k : Fin 3) : (Space →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (direction k)
  have h1 : dx (dx f j) i x = fderiv ℝ (fderiv ℝ f) x (direction i) (direction j) := by
    have hc := ((ev j).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ev j) ∘ fderiv ℝ f) x (direction i) = _
    rw [hc]
    rfl
  have h2 : dx (dx f i) j x = fderiv ℝ (fderiv ℝ f) x (direction j) (direction i) := by
    have hc := ((ev i).hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change fderiv ℝ (⇑(ev i) ∘ fderiv ℝ f) x (direction j) = _
    rw [hc]
    rfl
  rw [h1, h2]
  exact hsymm.eq (direction i) (direction j)

lemma dx_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    dx (dx f j) i = dx (dx f i) j := by
  ext x
  exact dx_comm_of_contDiffAt hf.contDiffAt i j

lemma pderivE_dx_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (hg : ContDiff ℝ ∞ g) (i : Fin 3) :
    ∀ α : List (Fin 3), pderivE α (dx g i) = dx (pderivE α g) i
  | [] => rfl
  | j :: α => by
      rw [pderivE_cons, pderivE_dx_comm hg i α, dx_comm (contDiff_pderivE hg α) j i, pderivE_cons]

lemma dx_comp_sub_left {K : Space → ℝ} (hK : Differentiable ℝ K) (x : Space) (i : Fin 3) :
    dx (fun y => K (x - y)) i = fun y => - dx K i (x - y) := by
  ext y
  have hsub : HasFDerivAt (fun y' : Space => x - y') (- ContinuousLinearMap.id ℝ Space) y := by
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    rw [zero_sub] at h0
    exact h0
  have hcomp : HasFDerivAt (K ∘ fun y' : Space => x - y')
      ((fderiv ℝ K (x - y)).comp (- ContinuousLinearMap.id ℝ Space)) y :=
    (hK (x - y)).hasFDerivAt.comp y hsub
  change fderiv ℝ (K ∘ fun y' : Space => x - y') y (direction i) = - dx K i (x - y)
  rw [hcomp.fderiv]
  simp [dx]

lemma integral_dx_conv_of_hasCompactSupport {K g : Space → ℝ}
    (hK : ContDiff ℝ ∞ K) (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g)
    (i : Fin 3) (x : Space) :
    ∫ y : Space, dx K i (x - y) * g y = ∫ y : Space, K (x - y) * dx g i y := by
  have hKx : ContDiff ℝ ∞ (fun y => K (x - y)) :=
    hK.comp (contDiff_const.sub contDiff_id)
  have hibp := integral_dx_mul_of_hasCompactSupport hKx hg hgsupp i
  rw [dx_comp_sub_left (hK.differentiable (by simp)) x i] at hibp
  have hneg : (∫ y : Space, - dx K i (x - y) * g y) = - ∫ y : Space, dx K i (x - y) * g y := by
    simp_rw [neg_mul]
    exact integral_neg _
  linarith

lemma integral_pderivE_conv_of_hasCompactSupport {K g : Space → ℝ}
    (hK : ContDiff ℝ ∞ K) (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g) :
    ∀ (α : List (Fin 3)) (x : Space),
      ∫ y : Space, pderivE α K (x - y) * g y = ∫ y : Space, K (x - y) * pderivE α g y
  | [], _ => rfl
  | i :: α, x => by
      rw [pderivE_cons,
        integral_dx_conv_of_hasCompactSupport (contDiff_pderivE hK α) hg hgsupp i x,
        integral_pderivE_conv_of_hasCompactSupport hK (contDiff_dx hg i)
          (hasCompactSupport_dx hgsupp i) α x,
        pderivE_dx_comm hg i α, pderivE_cons]

/-! ### 2.2. 1D Gaussian building block `g0` and Hermite polynomial bounds -/

lemma contDiff_g0 : ContDiff ℝ ∞ g0 := by
  unfold g0
  exact Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 4).neg)

lemma hasDerivAt_g0 (u : ℝ) : HasDerivAt g0 (- (u / 2) * g0 u) u := by
  unfold g0
  have h1 : HasDerivAt (fun x : ℝ => - (x ^ 2 / 4)) (- (2 * u / 4)) u := by
    convert ((hasDerivAt_pow 2 u).div_const 4).neg using 1
    simp
  convert h1.exp using 1
  ring

def hermitePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 => (hermitePoly n).derivative - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * hermitePoly n

lemma hermitePoly_ode :
    ∀ m : ℕ,
      (hermitePoly m).derivative.derivative -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (hermitePoly m).derivative +
        Polynomial.C ((m : ℝ) / 2) * hermitePoly m = 0
  | 0 => by simp [hermitePoly]
  | m + 1 => by
      set P := hermitePoly m
      set L := P.derivative.derivative - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * P.derivative +
        Polynomial.C ((m : ℝ) / 2) * P
      have hL : L = 0 := hermitePoly_ode m
      have hkey : (hermitePoly (m + 1)).derivative.derivative -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X * (hermitePoly (m + 1)).derivative +
          Polynomial.C (((m + 1 : ℕ) : ℝ) / 2) * hermitePoly (m + 1) =
          L.derivative - Polynomial.C (1 / 2 : ℝ) * Polynomial.X * L := by
        have hch : Polynomial.C (((m + 1 : ℕ) : ℝ) / 2) =
            Polynomial.C ((m : ℝ) / 2) + Polynomial.C (1 / 2 : ℝ) := by
          rw [← map_add]; congr 1; push_cast; ring
        rw [hch]
        simp only [hermitePoly, L, P, Polynomial.derivative_sub, Polynomial.derivative_add,
          Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
          Polynomial.derivative_zero, Polynomial.derivative_one]
        ring
      rw [hkey, hL, map_zero, mul_zero, sub_zero]

lemma iteratedDeriv_g0 :
    ∀ (n : ℕ) (u : ℝ), iteratedDeriv n g0 u = (hermitePoly n).eval u * g0 u
  | 0, u => by simp [hermitePoly]
  | n + 1, u => by
      rw [iteratedDeriv_succ, funext (iteratedDeriv_g0 n)]
      have hd : HasDerivAt (fun x => (hermitePoly n).eval x * g0 x)
          ((hermitePoly n).derivative.eval u * g0 u +
            (hermitePoly n).eval u * (- (u / 2) * g0 u)) u :=
        ((hermitePoly n).hasDerivAt u).mul (hasDerivAt_g0 u)
      rw [hd.deriv]
      simp [hermitePoly]
      ring

lemma abs_pow_mul_exp_neg_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |u| ^ k * Real.exp (- (c * u ^ 2)) ≤ B := by
  refine ⟨1 + (Nat.factorial k : ℝ) / c ^ k, by positivity, fun u => ?_⟩
  by_cases hu : |u| ≤ 1
  · have h1 : |u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
    have h2 : Real.exp (- (c * u ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg u])
    have h3 : |u| ^ k * Real.exp (- (c * u ^ 2)) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
    have hpos : 0 ≤ (Nat.factorial k : ℝ) / c ^ k := by positivity
    linarith
  · have hu' : 1 < |u| := lt_of_not_ge hu
    have hpow : |u| ^ k ≤ (u ^ 2) ^ k := by
      rw [← sq_abs, ← pow_mul]
      exact pow_le_pow_right₀ hu'.le (Nat.le_mul_of_pos_left k two_pos)
    have hexp : (c * u ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * u ^ 2) :=
      Real.pow_div_factorial_le_exp (c * u ^ 2) (by positivity) k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hck_pos : 0 < c ^ k := pow_pos hc k
    have hmul : (c * u ^ 2) ^ k / (Nat.factorial k : ℝ) * Real.exp (- (c * u ^ 2)) ≤ 1 := by
      calc
        (c * u ^ 2) ^ k / (Nat.factorial k : ℝ) * Real.exp (- (c * u ^ 2)) ≤
            Real.exp (c * u ^ 2) * Real.exp (- (c * u ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hbound : (u ^ 2) ^ k * Real.exp (- (c * u ^ 2)) ≤ (Nat.factorial k : ℝ) / c ^ k := by
      rw [le_div_iff₀ hck_pos]
      calc
        (u ^ 2) ^ k * Real.exp (- (c * u ^ 2)) * c ^ k =
            ((c * u ^ 2) ^ k / (Nat.factorial k : ℝ) * Real.exp (- (c * u ^ 2))) *
              (Nat.factorial k : ℝ) := by
          rw [mul_pow]
          field_simp [hfac_pos.ne']
        _ ≤ 1 * (Nat.factorial k : ℝ) := mul_le_mul_of_nonneg_right hmul hfac_pos.le
        _ = (Nat.factorial k : ℝ) := one_mul _
    have hstep : |u| ^ k * Real.exp (- (c * u ^ 2)) ≤ (u ^ 2) ^ k * Real.exp (- (c * u ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    linarith

lemma abs_poly_mul_exp_neg_le (P : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |P.eval u| * Real.exp (- (c * u ^ 2)) ≤ B := by
  choose Bf hBf_pos hBf using fun i : ℕ => abs_pow_mul_exp_neg_le i hc
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * Bf i, ?_, fun u => ?_⟩
  · have hsum : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * Bf i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hBf_pos i).le
    linarith
  · rw [Polynomial.eval_eq_sum_range]
    calc
      |∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * u ^ i| * Real.exp (- (c * u ^ 2)) ≤
          (∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i * u ^ i|) * Real.exp (- (c * u ^ 2)) :=
        mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_nonneg _)
      _ = ∑ i ∈ Finset.range (P.natDegree + 1),
            |P.coeff i| * (|u| ^ i * Real.exp (- (c * u ^ 2))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_pow, mul_assoc]
      _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * Bf i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hBf i u) (abs_nonneg _)
      _ ≤ 1 + ∑ i ∈ Finset.range (P.natDegree + 1), |P.coeff i| * Bf i := by linarith

lemma iteratedDeriv_g0_bound (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, |iteratedDeriv n g0 u| ≤ M * Real.exp (- (u ^ 2 / 8)) := by
  rcases abs_poly_mul_exp_neg_le (hermitePoly n) (c := 1 / 8) (by norm_num) with ⟨M, hM_pos, hM⟩
  refine ⟨M, hM_pos, fun u => ?_⟩
  rw [iteratedDeriv_g0, abs_mul]
  have hexp : |g0 u| = Real.exp (- ((1 / 8 : ℝ) * u ^ 2)) * Real.exp (- (u ^ 2 / 8)) := by
    unfold g0
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM u) (Real.exp_nonneg _)

/-! ### 2.3. 1D heat kernel `heat1D` and 3D heat kernel `heatKernel` -/

lemma heat1D_eq_exp {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    heat1D τ u = (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) * Real.exp (- (u ^ 2 / (4 * τ))) := by
  unfold heat1D g0
  congr 2
  have hsq : (τ ^ (- (1 / 2 : ℝ))) ^ (2 : ℕ) = τ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
    exact Real.rpow_neg_one τ
  rw [mul_pow, hsq]
  ring

lemma contDiff_heat1D (τ : ℝ) : ContDiff ℝ ∞ (heat1D τ) := by
  unfold heat1D
  exact contDiff_const.mul (contDiff_g0.comp (contDiff_const.mul contDiff_id))

lemma integral_heat1D {τ : ℝ} (hτ : 0 < τ) :
    ∫ u : ℝ, heat1D τ u = 1 := by
  have hrew : heat1D τ = fun u : ℝ =>
      (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) * Real.exp (- (1 / (4 * τ)) * u ^ 2) := by
    ext u
    rw [heat1D_eq_exp hτ u]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian (1 / (4 * τ))]
  have hpos : 0 < 4 * Real.pi * τ := by positivity
  have hdiv : Real.pi / (1 / (4 * τ)) = 4 * Real.pi * τ := by
    field_simp [hτ.ne']
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

lemma iteratedDeriv_const_mul_fn (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (x : ℝ), iteratedDeriv n (fun y => c * f y) x = c * iteratedDeriv n f x
  | 0, _ => rfl
  | n + 1, x => by
      have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) x := by
        rw [iteratedDeriv_eq_iterate]
        exact (hf.iterate_deriv n).differentiable (by simp) x
      rw [iteratedDeriv_succ, funext (iteratedDeriv_const_mul_fn c hf n),
        deriv_const_mul c hdiff, iteratedDeriv_succ]

lemma iteratedDeriv_heat1D {τ : ℝ} (hτ : 0 < τ) (n : ℕ) (u : ℝ) :
    iteratedDeriv n (heat1D τ) u =
      (4 * Real.pi) ^ (- (1 / 2 : ℝ)) * τ ^ (- ((n : ℝ) + 1) / 2) *
        (hermitePoly n).eval (τ ^ (- (1 / 2 : ℝ)) * u) * Real.exp (- (u ^ 2 / (4 * τ))) := by
  have hfn : heat1D τ = fun x =>
      (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) * g0 (τ ^ (- (1 / 2 : ℝ)) * x) := rfl
  have hg_comp : ContDiff ℝ ∞ (fun x : ℝ => g0 (τ ^ (- (1 / 2 : ℝ)) * x)) :=
    contDiff_g0.comp (contDiff_const.mul contDiff_id)
  have hg0_n : ContDiff ℝ n g0 := contDiff_g0.of_le (by simp)
  rw [hfn, iteratedDeriv_const_mul_fn _ hg_comp n u,
    congrFun (iteratedDeriv_comp_const_mul hg0_n (τ ^ (- (1 / 2 : ℝ)))) u]
  simp only [iteratedDeriv_g0]
  have hmul_rpow : (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) =
      (4 * Real.pi) ^ (- (1 / 2 : ℝ)) * τ ^ (- (1 / 2 : ℝ)) :=
    Real.mul_rpow (by positivity) hτ.le
  have hpow_rpow : (τ ^ (- (1 / 2 : ℝ))) ^ n = τ ^ (- (n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1; ring
  have hcomb : τ ^ (- (1 / 2 : ℝ)) * τ ^ (- (n : ℝ) / 2) = τ ^ (- ((n : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hτ]
    congr 1; ring
  have hg0 : g0 (τ ^ (- (1 / 2 : ℝ)) * u) = Real.exp (- (u ^ 2 / (4 * τ))) := by
    have := heat1D_eq_exp hτ u
    unfold heat1D at this
    have hcne : (4 * Real.pi * τ) ^ (- (1 / 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact mul_left_cancel₀ hcne this
  rw [hmul_rpow, hpow_rpow, hg0]
  calc
    (4 * Real.pi) ^ (- (1 / 2 : ℝ)) * τ ^ (- (1 / 2 : ℝ)) *
        (τ ^ (- (n : ℝ) / 2) * ((hermitePoly n).eval (τ ^ (- (1 / 2 : ℝ)) * u) *
          Real.exp (- (u ^ 2 / (4 * τ))))) =
      (4 * Real.pi) ^ (- (1 / 2 : ℝ)) * (τ ^ (- (1 / 2 : ℝ)) * τ ^ (- (n : ℝ) / 2)) *
        (hermitePoly n).eval (τ ^ (- (1 / 2 : ℝ)) * u) * Real.exp (- (u ^ 2 / (4 * τ))) := by ring
    _ = _ := by rw [hcomb]

lemma hasDerivAt_iteratedDeriv_heat1D_time {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (u : ℝ) :
    HasDerivAt (fun s => iteratedDeriv m (heat1D s) u)
      (iteratedDeriv (m + 2) (heat1D τ) u) τ := by
  set c : ℝ := (4 * Real.pi) ^ (- (1 / 2 : ℝ))
  set p : ℝ := - ((m : ℝ) + 1) / 2
  set v : ℝ := τ ^ (- (1 / 2 : ℝ)) * u
  set E : ℝ := Real.exp (- (u ^ 2 / (4 * τ)))
  have h_ev : (fun s => iteratedDeriv m (heat1D s) u) =ᶠ[𝓝 τ] fun s =>
      c * (s ^ p * (hermitePoly m).eval (s ^ (- (1 / 2 : ℝ)) * u) *
        Real.exp (- (u ^ 2 / (4 * s)))) := by
    filter_upwards [Ioi_mem_nhds hτ] with s hs
    rw [iteratedDeriv_heat1D hs m u]
    ring
  have hA : HasDerivAt (fun s : ℝ => s ^ p) (p * τ ^ (p - 1)) τ :=
    Real.hasDerivAt_rpow_const (Or.inl hτ.ne')
  have hv : HasDerivAt (fun s : ℝ => s ^ (- (1 / 2 : ℝ)) * u)
      ((- (1 / 2 : ℝ) * τ ^ (- (1 / 2 : ℝ) - 1)) * u) τ :=
    (Real.hasDerivAt_rpow_const (Or.inl hτ.ne')).mul_const u
  have hB : HasDerivAt (fun s : ℝ => (hermitePoly m).eval (s ^ (- (1 / 2 : ℝ)) * u))
      ((hermitePoly m).derivative.eval v * ((- (1 / 2 : ℝ) * τ ^ (- (1 / 2 : ℝ) - 1)) * u)) τ := by
    change HasDerivAt ((fun x => (hermitePoly m).eval x) ∘ fun s => s ^ (- (1 / 2 : ℝ)) * u) _ τ
    exact ((hermitePoly m).hasDerivAt v).comp τ hv
  have hE : HasDerivAt (fun s : ℝ => Real.exp (- (u ^ 2 / (4 * s))))
      (E * ((u ^ 2 / 4) * (τ ^ 2)⁻¹)) τ := by
    have h1 : HasDerivAt (fun s : ℝ => - ((u ^ 2 / 4) * s⁻¹)) ((u ^ 2 / 4) * (τ ^ 2)⁻¹) τ := by
      convert ((hasDerivAt_inv hτ.ne').const_mul (u ^ 2 / 4)).neg using 1
      ring
    have heq : (fun s : ℝ => Real.exp (- (u ^ 2 / (4 * s)))) =
        fun s : ℝ => Real.exp (- ((u ^ 2 / 4) * s⁻¹)) := by
      ext s; congr 1; ring
    have hE_eq : Real.exp (- ((u ^ 2 / 4) * τ⁻¹)) = E := by
      dsimp [E]; congr 1; ring
    rw [heq, ← hE_eq]
    exact h1.exp
  have hprod : HasDerivAt (fun s => c * (s ^ p * (hermitePoly m).eval (s ^ (- (1 / 2 : ℝ)) * u) *
      Real.exp (- (u ^ 2 / (4 * s)))))
      (c * (((p * τ ^ (p - 1)) * (hermitePoly m).eval v +
        τ ^ p * ((hermitePoly m).derivative.eval v *
          ((- (1 / 2 : ℝ) * τ ^ (- (1 / 2 : ℝ) - 1)) * u))) * E +
        (τ ^ p * (hermitePoly m).eval v) * (E * ((u ^ 2 / 4) * (τ ^ 2)⁻¹)))) τ :=
    (((hA.mul hB).mul hE).const_mul c)
  refine (hprod.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [iteratedDeriv_heat1D hτ (m + 2) u]
  have hp1 : τ ^ (p - 1) = τ ^ p * τ⁻¹ := by
    rw [Real.rpow_sub hτ, Real.rpow_one, div_eq_mul_inv]
  have hv1 : τ ^ (- (1 / 2 : ℝ) - 1) = τ ^ (- (1 / 2 : ℝ)) * τ⁻¹ := by
    rw [Real.rpow_sub hτ, Real.rpow_one, div_eq_mul_inv]
  have hp2 : τ ^ (- (((m + 2 : ℕ) : ℝ) + 1) / 2) = τ ^ p * τ⁻¹ := by
    rw [← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
    congr 1; dsimp [p]; push_cast; ring
  have hode := congrArg (Polynomial.eval v) (hermitePoly_ode m)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at hode
  have hPm2 : (hermitePoly (m + 2)).eval v =
      p * (hermitePoly m).eval v - (1 / 2 : ℝ) * v * (hermitePoly m).derivative.eval v +
        (1 / 4 : ℝ) * v ^ 2 * (hermitePoly m).eval v := by
    simp only [hermitePoly, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    dsimp [p]
    linarith
  change _ = c * τ ^ (- (((m + 2 : ℕ) : ℝ) + 1) / 2) * (hermitePoly (m + 2)).eval v * E
  rw [hp1, hv1, hp2, hPm2]
  have hsq : (τ ^ (- (1 / 2 : ℝ))) ^ (2 : ℕ) = τ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num; exact Real.rpow_neg_one τ
  have hu2 : (u ^ 2 / 4) * (τ ^ 2)⁻¹ = (1 / 4 : ℝ) * τ⁻¹ * v ^ 2 := by
    dsimp [v]; rw [mul_pow, hsq]; field_simp [hτ.ne']
  rw [hu2]
  dsimp [v]
  ring

lemma dx_comp_coord {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) (j i : Fin 3) (z : Space) :
    dx (fun y : Space => ψ (y j)) i z = if i = j then deriv ψ (z j) else 0 := by
  let L : Space →L[ℝ] ℝ := EuclideanSpace.proj j
  have hfd := (hψ (z j)).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt
  change fderiv ℝ (ψ ∘ ⇑L) z (direction i) = _
  rw [hfd.fderiv]
  change deriv ψ (z j) * (direction i j) = _
  by_cases hij : i = j
  · subst hij; simp [direction]
  · have hji : j ≠ i := fun h => hij h.symm
    simp [direction, hij, hji, Pi.single_eq_of_ne hji]

lemma pderivE_prod_three {φ : Fin 3 → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) :
    ∀ (α : List (Fin 3)) (z : Space),
      pderivE α (fun y : Space => ∏ j : Fin 3, φ j (y j)) z =
        ∏ j : Fin 3, iteratedDeriv (α.count j) (φ j) (z j)
  | [], z => by simp
  | i :: α, z => by
      have ih : pderivE α (fun y : Space => ∏ j : Fin 3, φ j (y j)) =
          fun y : Space => ∏ j : Fin 3, iteratedDeriv (α.count j) (φ j) (y j) := by
        ext y; exact pderivE_prod_three hφ α y
      rw [pderivE_cons, ih]
      let ψ : Fin 3 → ℝ → ℝ := fun j => iteratedDeriv (α.count j) (φ j)
      have hψ_diff : ∀ j, Differentiable ℝ (ψ j) := by
        intro j
        dsimp [ψ]
        rw [iteratedDeriv_eq_iterate]
        exact ((hφ j).iterate_deriv (α.count j)).differentiable (by simp)
      have h3 : (fun y : Space => ∏ j : Fin 3, ψ j (y j)) =
          fun y : Space => (ψ 0 (y 0) * ψ 1 (y 1)) * ψ 2 (y 2) := by
        ext y; simp [Fin.prod_univ_three, mul_assoc]
      change dx (fun y : Space => ∏ j : Fin 3, ψ j (y j)) i z = _
      rw [h3]
      have hd_coord : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Space => ψ j (y j)) z := by
        intro j
        let L : Space →L[ℝ] ℝ := EuclideanSpace.proj j
        change DifferentiableAt ℝ (ψ j ∘ ⇑L) z
        exact (hψ_diff j (z j)).comp z L.differentiableAt
      have hd01 : DifferentiableAt ℝ (fun y : Space => ψ 0 (y 0) * ψ 1 (y 1)) z :=
        (hd_coord 0).mul (hd_coord 1)
      rw [dx_mul (f := fun y : Space => ψ 0 (y 0) * ψ 1 (y 1)) (g := fun y : Space => ψ 2 (y 2))
          hd01 (hd_coord 2) i,
        dx_mul (f := fun y : Space => ψ 0 (y 0)) (g := fun y : Space => ψ 1 (y 1))
          (hd_coord 0) (hd_coord 1) i,
        dx_comp_coord (hψ_diff 0) 0 i z, dx_comp_coord (hψ_diff 1) 1 i z,
        dx_comp_coord (hψ_diff 2) 2 i z, Fin.prod_univ_three]
      fin_cases i <;>
        simp [ψ, ← iteratedDeriv_succ, mul_assoc]

lemma pderivE_heatKernel (τ : ℝ) (α : List (Fin 3)) (z : Space) :
    pderivE α (heatKernel τ) z =
      ∏ j : Fin 3, iteratedDeriv (α.count j) (heat1D τ) (z j) :=
  pderivE_prod_three (fun _ => contDiff_heat1D τ) α z

lemma contDiff_heatKernel (τ : ℝ) : ContDiff ℝ ∞ (heatKernel τ) := by
  have h3 : heatKernel τ = fun z : Space =>
      (heat1D τ (z 0) * heat1D τ (z 1)) * heat1D τ (z 2) := by
    ext z; simp [heatKernel, Fin.prod_univ_three, mul_assoc]
  rw [h3]
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ (fun z : Space => heat1D τ (z j)) := fun j =>
    (contDiff_heat1D τ).comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff
  exact ((hc 0).mul (hc 1)).mul (hc 2)

lemma integral_heatKernel {τ : ℝ} (hτ : 0 < τ) :
    ∫ z : Space, heatKernel τ z = 1 := by
  unfold heatKernel
  rw [integral_space_prod]
  simp [integral_heat1D hτ]

lemma length_eq_sum_count : ∀ α : List (Fin 3),
    α.length = ∑ j : Fin 3, α.count j
  | [] => by simp
  | i :: α => by
      rw [List.length_cons, length_eq_sum_count α, Fin.sum_univ_three, Fin.sum_univ_three]
      fin_cases i <;> simp <;> omega

lemma hasDerivAt_pderivE_heatKernel_time {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) (z : Space) :
    HasDerivAt (fun s => pderivE α (heatKernel s) z)
      (lap (pderivE α (heatKernel τ)) z) τ := by
  have hrew : (fun s => pderivE α (heatKernel s) z) = fun s =>
      (iteratedDeriv (α.count 0) (heat1D s) (z 0) *
        iteratedDeriv (α.count 1) (heat1D s) (z 1)) *
        iteratedDeriv (α.count 2) (heat1D s) (z 2) := by
    ext s; rw [pderivE_heatKernel, Fin.prod_univ_three, mul_assoc]
  rw [hrew]
  have h0 := hasDerivAt_iteratedDeriv_heat1D_time hτ (α.count 0) (z 0)
  have h1 := hasDerivAt_iteratedDeriv_heat1D_time hτ (α.count 1) (z 1)
  have h2 := hasDerivAt_iteratedDeriv_heat1D_time hτ (α.count 2) (z 2)
  refine ((h0.mul h1).mul h2).congr_deriv ?_
  unfold lap
  rw [Fin.sum_univ_three]
  have hd : ∀ j : Fin 3, dx (dx (pderivE α (heatKernel τ)) j) j z =
      pderivE (j :: j :: α) (heatKernel τ) z := fun _ => rfl
  rw [hd 0, hd 1, hd 2, pderivE_heatKernel, pderivE_heatKernel, pderivE_heatKernel,
    Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three]
  have hc01 : List.count (1 : Fin 3) (0 :: 0 :: α) = α.count 1 := by simp
  have hc02 : List.count (2 : Fin 3) (0 :: 0 :: α) = α.count 2 := by simp
  have hc10 : List.count (0 : Fin 3) (1 :: 1 :: α) = α.count 0 := by simp
  have hc12 : List.count (2 : Fin 3) (1 :: 1 :: α) = α.count 2 := by simp
  have hc20 : List.count (0 : Fin 3) (2 :: 2 :: α) = α.count 0 := by simp
  have hc21 : List.count (1 : Fin 3) (2 :: 2 :: α) = α.count 1 := by simp
  have hc00 : List.count (0 : Fin 3) (0 :: 0 :: α) = α.count 0 + 2 := by simp
  have hc11 : List.count (1 : Fin 3) (1 :: 1 :: α) = α.count 1 + 2 := by simp
  have hc22 : List.count (2 : Fin 3) (2 :: 2 :: α) = α.count 2 + 2 := by simp
  rw [hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22]
  dsimp only [Pi.mul_apply]
  ring

lemma pderivE_heatKernel_scale {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) (z : Space) :
    pderivE α (heatKernel τ) z =
      τ ^ (- ((α.length : ℝ) + 3) / 2) * pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z) := by
  rw [pderivE_heatKernel, pderivE_heatKernel]
  have h1 : ∀ j : Fin 3,
      iteratedDeriv (α.count j) (heat1D τ) (z j) =
        τ ^ (- ((α.count j : ℝ) + 1) / 2) *
          iteratedDeriv (α.count j) (heat1D 1) ((τ ^ (- (1 / 2 : ℝ)) • z) j) := by
    intro j
    rw [iteratedDeriv_heat1D hτ, iteratedDeriv_heat1D zero_lt_one]
    have hsmul : (τ ^ (- (1 / 2 : ℝ)) • z) j = τ ^ (- (1 / 2 : ℝ)) * z j := rfl
    have hexp_eq : (τ ^ (- (1 / 2 : ℝ)) * z j) ^ 2 / (4 * 1) = (z j) ^ 2 / (4 * τ) := by
      have hsq : (τ ^ (- (1 / 2 : ℝ))) ^ (2 : ℕ) = τ⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num; exact Real.rpow_neg_one τ
      rw [mul_pow, hsq]; ring
    rw [hsmul, hexp_eq]
    simp only [Real.one_rpow, one_mul, mul_one]
    ring
  simp_rw [h1, Fin.prod_univ_three]
  have hexp_sum : τ ^ (- ((α.count 0 : ℝ) + 1) / 2) *
      τ ^ (- ((α.count 1 : ℝ) + 1) / 2) *
      τ ^ (- ((α.count 2 : ℝ) + 1) / 2) = τ ^ (- ((α.length : ℝ) + 3) / 2) := by
    rw [← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1
    have hlen := length_eq_sum_count α
    rw [Fin.sum_univ_three] at hlen
    have hlenR : (α.length : ℝ) = (α.count 0 : ℝ) + (α.count 1 : ℝ) + (α.count 2 : ℝ) := by
      exact_mod_cast hlen
    rw [hlenR]; ring
  calc
    (τ ^ (- ((α.count 0 : ℝ) + 1) / 2) * iteratedDeriv (α.count 0) (heat1D 1) _) *
      (τ ^ (- ((α.count 1 : ℝ) + 1) / 2) * iteratedDeriv (α.count 1) (heat1D 1) _) *
      (τ ^ (- ((α.count 2 : ℝ) + 1) / 2) * iteratedDeriv (α.count 2) (heat1D 1) _) =
    (τ ^ (- ((α.count 0 : ℝ) + 1) / 2) * τ ^ (- ((α.count 1 : ℝ) + 1) / 2) *
      τ ^ (- ((α.count 2 : ℝ) + 1) / 2)) *
      (iteratedDeriv (α.count 0) (heat1D 1) _ * iteratedDeriv (α.count 1) (heat1D 1) _ *
        iteratedDeriv (α.count 2) (heat1D 1) _) := by ring
    _ = _ := by rw [hexp_sum]

lemma norm_sq_space (z : Space) :
    ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
  · exact Finset.sum_nonneg fun j _ => sq_nonneg _

lemma abs_pderivE_heatKernel_one_le (α : List (Fin 3)) :
    ∃ M : ℝ, 0 < M ∧ ∀ w : Space,
      |pderivE α (heatKernel 1) w| ≤ M * Real.exp (- (‖w‖ ^ 2 / 8)) := by
  rcases iteratedDeriv_g0_bound (α.count 0) with ⟨M0, hM0_pos, hM0⟩
  rcases iteratedDeriv_g0_bound (α.count 1) with ⟨M1, hM1_pos, hM1⟩
  rcases iteratedDeriv_g0_bound (α.count 2) with ⟨M2, hM2_pos, hM2⟩
  set c : ℝ := (4 * Real.pi) ^ (- (1 / 2 : ℝ))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c ^ 3 * M0 * M1 * M2, by positivity, fun w => ?_⟩
  rw [pderivE_heatKernel, Fin.prod_univ_three, abs_mul, abs_mul]
  have h1 : ∀ j : Fin 3, iteratedDeriv (α.count j) (heat1D 1) (w j) =
      c * iteratedDeriv (α.count j) g0 (w j) := by
    intro j
    have hf : heat1D 1 = fun u => c * g0 u := by
      ext u; unfold heat1D; simp [c]
    rw [hf, iteratedDeriv_const_mul_fn c contDiff_g0 (α.count j) (w j)]
  rw [h1 0, h1 1, h1 2, abs_mul, abs_mul, abs_mul, abs_of_pos hc_pos]
  calc
    (c * |iteratedDeriv (α.count 0) g0 (w 0)|) * (c * |iteratedDeriv (α.count 1) g0 (w 1)|) *
        (c * |iteratedDeriv (α.count 2) g0 (w 2)|) ≤
      (c * (M0 * Real.exp (- ((w 0) ^ 2 / 8)))) *
        (c * (M1 * Real.exp (- ((w 1) ^ 2 / 8)))) *
        (c * (M2 * Real.exp (- ((w 2) ^ 2 / 8)))) := by
      gcongr
      · exact hM0 (w 0)
      · exact hM1 (w 1)
      · exact hM2 (w 2)
    _ = (c ^ 3 * M0 * M1 * M2) *
          (Real.exp (- ((w 0) ^ 2 / 8)) * Real.exp (- ((w 1) ^ 2 / 8)) *
            Real.exp (- ((w 2) ^ 2 / 8))) := by ring
    _ = (c ^ 3 * M0 * M1 * M2) * Real.exp (- (‖w‖ ^ 2 / 8)) := by
      rw [← Real.exp_add, ← Real.exp_add, norm_sq_space]
      congr 2; ring

lemma abs_pderivE_heatKernel_le (α : List (Fin 3)) :
    ∃ M : ℝ, 0 < M ∧ ∀ {τ : ℝ}, 0 < τ → ∀ z : Space,
      |pderivE α (heatKernel τ) z| ≤
        M * τ ^ (- ((α.length : ℝ) + 3) / 2) * Real.exp (- (‖z‖ ^ 2 / (8 * τ))) := by
  rcases abs_pderivE_heatKernel_one_le α with ⟨M, hM_pos, hM⟩
  refine ⟨M, hM_pos, fun {τ} hτ z => ?_⟩
  rw [pderivE_heatKernel_scale hτ α z, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  have hnorm : ‖τ ^ (- (1 / 2 : ℝ)) • z‖ ^ 2 / 8 = ‖z‖ ^ 2 / (8 * τ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hτ _), mul_pow]
    have hsq : (τ ^ (- (1 / 2 : ℝ))) ^ (2 : ℕ) = τ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num; exact Real.rpow_neg_one τ
    rw [hsq]; ring
  calc
    τ ^ (- ((α.length : ℝ) + 3) / 2) * |pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z)| ≤
      τ ^ (- ((α.length : ℝ) + 3) / 2) *
        (M * Real.exp (- (‖τ ^ (- (1 / 2 : ℝ)) • z‖ ^ 2 / 8))) :=
      mul_le_mul_of_nonneg_left (hM _) (Real.rpow_pos_of_pos hτ _).le
    _ = M * τ ^ (- ((α.length : ℝ) + 3) / 2) * Real.exp (- (‖z‖ ^ 2 / (8 * τ))) := by
      rw [hnorm]; ring

lemma abs_pderivE_heatKernel_le_of_sep (α : List (Fin 3)) {τ₀ δ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hδ₀ : 0 < δ₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ {τ : ℝ}, 0 < τ → τ ≤ 2 → ∀ {z : Space},
      (τ₀ ≤ τ ∨ δ₀ ≤ ‖z‖) → |pderivE α (heatKernel τ) z| ≤ B := by
  rcases abs_pderivE_heatKernel_le α with ⟨M, hM_pos, hM⟩
  let k : ℕ := α.length + 3
  let B₁ : ℝ := M * τ₀ ^ (- ((α.length : ℝ) + 3) / 2)
  let B₂ : ℝ := M * (Nat.factorial k : ℝ) * (8 / δ₀ ^ 2) ^ k * (2 : ℝ) ^ (((k : ℝ)) / 2)
  refine ⟨B₁ + B₂, by positivity, fun {τ} hτ hτ2 {z} hsep => ?_⟩
  have hbase := hM hτ z
  rcases hsep with hτ_ge | hz_ge
  · have hexp_nonpos : - ((α.length : ℝ) + 3) / 2 ≤ 0 := by
      have : (0 : ℝ) ≤ (α.length : ℝ) + 3 := by positivity
      linarith
    have hrpow : τ ^ (- ((α.length : ℝ) + 3) / 2) ≤ τ₀ ^ (- ((α.length : ℝ) + 3) / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ₀ hτ_ge hexp_nonpos
    have hexp1 : Real.exp (- (‖z‖ ^ 2 / (8 * τ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h1 : |pderivE α (heatKernel τ) z| ≤ B₁ := by
      calc
        |pderivE α (heatKernel τ) z| ≤
            M * τ ^ (- ((α.length : ℝ) + 3) / 2) * 1 :=
          hbase.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
        _ ≤ B₁ := by simp only [mul_one, B₁]; gcongr
    have hB2_pos : 0 ≤ B₂ := by positivity
    linarith
  · have hX_nonneg : 0 ≤ ‖z‖ ^ 2 / (8 * τ) := by positivity
    have hfact : (‖z‖ ^ 2 / (8 * τ)) ^ k / (Nat.factorial k : ℝ) ≤
        Real.exp (‖z‖ ^ 2 / (8 * τ)) :=
      Real.pow_div_factorial_le_exp (‖z‖ ^ 2 / (8 * τ)) hX_nonneg k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    have hδ_sq : δ₀ ^ 2 ≤ ‖z‖ ^ 2 := sq_le_sq' (by linarith) hz_ge
    have hexp_bound : Real.exp (- (‖z‖ ^ 2 / (8 * τ))) ≤
        (Nat.factorial k : ℝ) * (8 / δ₀ ^ 2) ^ k * τ ^ k := by
      have h1 : (‖z‖ ^ 2 / (8 * τ)) ^ k / (Nat.factorial k : ℝ) *
          Real.exp (- (‖z‖ ^ 2 / (8 * τ))) ≤ 1 := by
        calc
          _ ≤ Real.exp (‖z‖ ^ 2 / (8 * τ)) * Real.exp (- (‖z‖ ^ 2 / (8 * τ))) :=
            mul_le_mul_of_nonneg_right hfact (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : (δ₀ ^ 2 / (8 * τ)) ^ k / (Nat.factorial k : ℝ) *
          Real.exp (- (‖z‖ ^ 2 / (8 * τ))) ≤ 1 := by
        refine le_trans ?_ h1
        gcongr
      have hpos_d : 0 < (δ₀ ^ 2 / (8 * τ)) ^ k := by positivity
      have h3 : Real.exp (- (‖z‖ ^ 2 / (8 * τ))) ≤
          (Nat.factorial k : ℝ) / (δ₀ ^ 2 / (8 * τ)) ^ k := by
        rw [le_div_iff₀ hpos_d]
        calc
          Real.exp (- (‖z‖ ^ 2 / (8 * τ))) * (δ₀ ^ 2 / (8 * τ)) ^ k =
              ((δ₀ ^ 2 / (8 * τ)) ^ k / (Nat.factorial k : ℝ) *
                Real.exp (- (‖z‖ ^ 2 / (8 * τ)))) * (Nat.factorial k : ℝ) := by
            field_simp [hfac_pos.ne']
          _ ≤ 1 * (Nat.factorial k : ℝ) := mul_le_mul_of_nonneg_right h2 hfac_pos.le
          _ = (Nat.factorial k : ℝ) := one_mul _
      refine h3.trans (le_of_eq ?_)
      have hδ2 : δ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hδ₀.ne'
      rw [div_pow, div_pow, mul_pow]
      field_simp [hδ2, hτ.ne']
    have hτ_comb : τ ^ (- ((α.length : ℝ) + 3) / 2) * (τ ^ k : ℝ) = τ ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast τ k, ← Real.rpow_add hτ]
      congr 1
      dsimp [k]; push_cast; ring
    have hτ_le2 : τ ^ ((k : ℝ) / 2) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
      Real.rpow_le_rpow hτ.le hτ2 (by positivity)
    have h2 : |pderivE α (heatKernel τ) z| ≤ B₂ := by
      calc
        |pderivE α (heatKernel τ) z| ≤
            M * τ ^ (- ((α.length : ℝ) + 3) / 2) *
              ((Nat.factorial k : ℝ) * (8 / δ₀ ^ 2) ^ k * τ ^ k) :=
          hbase.trans (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
        _ = M * (Nat.factorial k : ℝ) * (8 / δ₀ ^ 2) ^ k *
              (τ ^ (- ((α.length : ℝ) + 3) / 2) * τ ^ k) := by ring
        _ = M * (Nat.factorial k : ℝ) * (8 / δ₀ ^ 2) ^ k * τ ^ ((k : ℝ) / 2) := by rw [hτ_comb]
        _ ≤ B₂ := by dsimp [B₂]; gcongr
    have hB1_pos : 0 ≤ B₁ := by positivity
    linarith

lemma integrable_exp_neg_norm_sq_div {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : Space => Real.exp (- (‖w‖ ^ 2 / c))) := by
  have heq : (fun w : Space => Real.exp (- (‖w‖ ^ 2 / c))) =
      fun w : Space => ∏ j : Fin 3, Real.exp (- (c⁻¹) * (w j) ^ 2) := by
    ext w
    rw [Fin.prod_univ_three, ← Real.exp_add, ← Real.exp_add, norm_sq_space]
    congr 1; ring
  rw [heq]
  exact integrable_space_prod fun _ => integrable_exp_neg_mul_sq (inv_pos.2 hc)

lemma integrable_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) :
    Integrable (pderivE α (heatKernel τ)) := by
  rcases abs_pderivE_heatKernel_le α with ⟨M, _, hM⟩
  refine ((integrable_exp_neg_norm_sq_div (by positivity : 0 < 8 * τ)).const_mul
    (M * τ ^ (- ((α.length : ℝ) + 3) / 2))).mono' ?_ ?_
  · exact (contDiff_pderivE (contDiff_heatKernel τ) α).continuous.aestronglyMeasurable
  · filter_upwards with z
    simpa [Real.norm_eq_abs] using hM hτ z

lemma integrable_rpow_half_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) :
    Integrable (fun z : Space => ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel τ) z|) := by
  rcases abs_pderivE_heatKernel_le α with ⟨M, hM_pos, hM⟩
  let A : ℝ := M * τ ^ (- ((α.length : ℝ) + 3) / 2) * (1 + 16 * τ)
  refine ((integrable_exp_neg_norm_sq_div (by positivity : 0 < 16 * τ)).const_mul A).mono' ?_ ?_
  · have hc1 : Continuous (fun z : Space => ‖z‖ ^ (1 / 2 : ℝ)) :=
      continuous_norm.rpow_const fun _ => Or.inr (by norm_num)
    have hc2 : Continuous (fun z : Space => |pderivE α (heatKernel τ) z|) :=
      (contDiff_pderivE (contDiff_heatKernel τ) α).continuous.abs
    exact (hc1.mul hc2).aestronglyMeasurable
  · filter_upwards with z
    have hnn : 0 ≤ ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel τ) z| := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hrpow_le : ‖z‖ ^ (1 / 2 : ℝ) ≤ 1 + ‖z‖ ^ 2 := by
      by_cases hz1 : ‖z‖ ≤ 1
      · have h1 : ‖z‖ ^ (1 / 2 : ℝ) ≤ 1 ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg z) hz1 (by norm_num)
        rw [Real.one_rpow] at h1
        nlinarith [sq_nonneg ‖z‖]
      · have hz1' : 1 < ‖z‖ := lt_of_not_ge hz1
        have h1 : ‖z‖ ^ (1 / 2 : ℝ) ≤ ‖z‖ ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz1'.le (by norm_num)
        rw [Real.rpow_ofNat] at h1
        linarith
    have hexp_split : Real.exp (- (‖z‖ ^ 2 / (8 * τ))) =
        Real.exp (- (‖z‖ ^ 2 / (16 * τ))) * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlin_exp : (1 + ‖z‖ ^ 2) * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) ≤ 1 + 16 * τ := by
      have hle_exp : ‖z‖ ^ 2 / (16 * τ) ≤ Real.exp (‖z‖ ^ 2 / (16 * τ)) := by
        linarith [Real.add_one_le_exp (‖z‖ ^ 2 / (16 * τ))]
      have h1 : (‖z‖ ^ 2 / (16 * τ)) * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) ≤ 1 := by
        calc
          _ ≤ Real.exp (‖z‖ ^ 2 / (16 * τ)) * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) :=
            mul_le_mul_of_nonneg_right hle_exp (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : ‖z‖ ^ 2 * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) ≤ 16 * τ := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * τ)
        field_simp [hτ.ne'] at this
        linarith
      have h3 : 1 * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) ≤ 1 := by
        rw [one_mul]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      linarith
    calc
      ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel τ) z| ≤
          (1 + ‖z‖ ^ 2) * (M * τ ^ (- ((α.length : ℝ) + 3) / 2) *
            Real.exp (- (‖z‖ ^ 2 / (8 * τ)))) :=
        mul_le_mul hrpow_le (hM hτ z) (abs_nonneg _) (by positivity)
      _ = M * τ ^ (- ((α.length : ℝ) + 3) / 2) *
            ((1 + ‖z‖ ^ 2) * Real.exp (- (‖z‖ ^ 2 / (16 * τ)))) *
            Real.exp (- (‖z‖ ^ 2 / (16 * τ))) := by rw [hexp_split]; ring
      _ ≤ A * Real.exp (- (‖z‖ ^ 2 / (16 * τ))) := by
        dsimp [A]
        gcongr

lemma integral_abs_pderivE_heatKernel_eq {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) :
    ∫ z : Space, |pderivE α (heatKernel τ) z| =
      τ ^ (- (α.length : ℝ) / 2) * ∫ w : Space, |pderivE α (heatKernel 1) w| := by
  have hrew : (fun z : Space => |pderivE α (heatKernel τ) z|) =
      fun z : Space => τ ^ (- ((α.length : ℝ) + 3) / 2) *
        |pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z)| := by
    ext z
    rw [pderivE_heatKernel_scale hτ α z, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _)]
  rw [hrew, integral_const_mul]
  have hR_pos : 0 < τ ^ (- (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space))
    (fun w : Space => |pderivE α (heatKernel 1) w|) (τ ^ (- (1 / 2 : ℝ))) (hR := hR_pos.le)
  rw [hsmul, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  have hpow3 : ((τ ^ (- (1 / 2 : ℝ))) ^ (3 : ℕ))⁻¹ = τ ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_neg hτ.le]
    congr 1; norm_num
  rw [hpow3, ← Real.rpow_add hτ]
  congr 1; ring

lemma integral_rpow_half_abs_pderivE_heatKernel_eq {τ : ℝ} (hτ : 0 < τ) (α : List (Fin 3)) :
    ∫ z : Space, ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel τ) z| =
      τ ^ (- ((α.length : ℝ) - 1 / 2) / 2) *
        ∫ w : Space, ‖w‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel 1) w| := by
  have hR_pos : 0 < τ ^ (- (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  have hrew : (fun z : Space => ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel τ) z|) =
      fun z : Space => τ ^ (- ((α.length : ℝ) + 3 - 1 / 2) / 2) *
        (‖τ ^ (- (1 / 2 : ℝ)) • z‖ ^ (1 / 2 : ℝ) *
          |pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z)|) := by
    ext z
    rw [pderivE_heatKernel_scale hτ α z, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hτ _),
      norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
      Real.mul_rpow hR_pos.le (norm_nonneg z)]
    have hrp : (τ ^ (- (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) = τ ^ (- (1 / 4 : ℝ)) := by
      rw [← Real.rpow_mul hτ.le]; congr 1; norm_num
    rw [hrp]
    have hcomb : τ ^ (- ((α.length : ℝ) + 3 - 1 / 2) / 2) * τ ^ (- (1 / 4 : ℝ)) =
        τ ^ (- ((α.length : ℝ) + 3) / 2) := by
      rw [← Real.rpow_add hτ]; congr 1; ring
    calc
      ‖z‖ ^ (1 / 2 : ℝ) * (τ ^ (- ((α.length : ℝ) + 3) / 2) *
          |pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z)|) =
        (τ ^ (- ((α.length : ℝ) + 3 - 1 / 2) / 2) * τ ^ (- (1 / 4 : ℝ))) *
          ‖z‖ ^ (1 / 2 : ℝ) *
          |pderivE α (heatKernel 1) (τ ^ (- (1 / 2 : ℝ)) • z)| := by rw [hcomb]; ring
      _ = _ := by ring
  rw [hrew, integral_const_mul]
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Space))
    (fun w : Space => ‖w‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel 1) w|)
    (τ ^ (- (1 / 2 : ℝ))) (hR := hR_pos.le)
  rw [hsmul, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1
  have hpow3 : ((τ ^ (- (1 / 2 : ℝ))) ^ (3 : ℕ))⁻¹ = τ ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_neg hτ.le]
    congr 1; norm_num
  rw [hpow3, ← Real.rpow_add hτ]
  congr 1; ring

/-! ### 2.4. The Oseen-Duhamel kernel `K_{a, m, ℓ}(τ, z)` -/

lemma integrableOn_Ioi_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ)
    (α : List (Fin 3)) (hα : 1 ≤ α.length) (z : Space) :
    IntegrableOn (fun σ : ℝ => pderivE α (heatKernel σ) z) (Ioi τ) := by
  rcases abs_pderivE_heatKernel_le α with ⟨M, _, hM⟩
  have hlt : - ((α.length : ℝ) + 3) / 2 < -1 := by
    have h1 : (1 : ℝ) ≤ (α.length : ℝ) := by exact_mod_cast hα
    linarith
  have hdom : IntegrableOn (fun σ : ℝ => M * σ ^ (- ((α.length : ℝ) + 3) / 2)) (Ioi τ) :=
    (integrableOn_Ioi_rpow_of_lt hlt hτ).const_mul M
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun σ : ℝ => pderivE α (heatKernel σ) z) (Ioi τ) := by
      intro σ hσ
      exact (hasDerivAt_pderivE_heatKernel_time (hτ.trans hσ) α z).continuousAt.continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    have h0 : 0 < σ := hτ.trans hσ
    rw [Real.norm_eq_abs]
    have hexp1 : Real.exp (- (‖z‖ ^ 2 / (8 * σ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    calc
      |pderivE α (heatKernel σ) z| ≤
          M * σ ^ (- ((α.length : ℝ) + 3) / 2) * 1 :=
        (hM h0 z).trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      _ = M * σ ^ (- ((α.length : ℝ) + 3) / 2) := mul_one _

lemma hasFDerivAt_integral_Ioi_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ)
    (α : List (Fin 3)) (hα : 1 ≤ α.length) (z₀ : Space) :
    HasFDerivAt (fun z : Space => ∫ σ in Ioi τ, pderivE α (heatKernel σ) z)
      (∫ σ in Ioi τ, fderiv ℝ (pderivE α (heatKernel σ)) z₀) z₀ := by
  choose Mf hMf_pos hMf using fun i : Fin 3 => abs_pderivE_heatKernel_le (i :: α)
  let Msum : ℝ := ∑ i : Fin 3, Mf i
  let p : ℝ := - ((α.length : ℝ) + 4) / 2
  have hp_lt : p < -1 := by
    have h1 : (1 : ℝ) ≤ (α.length : ℝ) := by exact_mod_cast hα
    dsimp [p]; linarith
  have hbound_int : Integrable (fun σ : ℝ => Msum * σ ^ p) (volume.restrict (Ioi τ)) :=
    (integrableOn_Ioi_rpow_of_lt hp_lt hτ).const_mul Msum
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := univ) univ_mem
    (F := fun z σ => pderivE α (heatKernel σ) z)
    (F' := fun z σ => fderiv ℝ (pderivE α (heatKernel σ)) z)
    (bound := fun σ => Msum * σ ^ p)
    ?_ ?_ ?_ ?_ hbound_int ?_
  · exact Eventually.of_forall fun z =>
      (integrableOn_Ioi_pderivE_heatKernel hτ α hα z).aestronglyMeasurable
  · exact integrableOn_Ioi_pderivE_heatKernel hτ α hα z₀
  · have hsum_eq : (fun σ : ℝ => fderiv ℝ (pderivE α (heatKernel σ)) z₀) =
        fun σ : ℝ =>
          ((pderivE (0 :: α) (heatKernel σ) z₀) • (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ) +
            (pderivE (1 :: α) (heatKernel σ) z₀) • (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ)) +
            (pderivE (2 :: α) (heatKernel σ) z₀) • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) := by
      ext σ v
      conv_lhs => arg 2; rw [space_eq_sum_direction v]
      rw [map_sum, Fin.sum_univ_three]
      simp [map_smul, pderivE_cons, dx, add_assoc]
      ring
    rw [hsum_eq]
    have hm : ∀ i : Fin 3, AEStronglyMeasurable
        (fun σ : ℝ => (pderivE (i :: α) (heatKernel σ) z₀) •
          (EuclideanSpace.proj i : Space →L[ℝ] ℝ)) (volume.restrict (Ioi τ)) := fun i =>
      ((integrableOn_Ioi_pderivE_heatKernel hτ (i :: α) (by simp) z₀).aestronglyMeasurable).smul_const _
    exact ((hm 0).add (hm 1)).add (hm 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ z _
    have hσ0 : 0 < σ := hτ.trans hσ
    calc
      ‖fderiv ℝ (pderivE α (heatKernel σ)) z‖ ≤
          ∑ i : Fin 3, ‖fderiv ℝ (pderivE α (heatKernel σ)) z (direction i)‖ :=
        clm_opNorm_le_sum_direction _
      _ = ∑ i : Fin 3, |pderivE (i :: α) (heatKernel σ) z| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs]; rfl
      _ ≤ ∑ i : Fin 3, Mf i * σ ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hexp1 : Real.exp (- (‖z‖ ^ 2 / (8 * σ))) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        have hMi : 0 ≤ Mf i * σ ^ (- (((i :: α).length : ℝ) + 3) / 2) :=
          mul_nonneg (hMf_pos i).le (Real.rpow_pos_of_pos hσ0 _).le
        have h1 := (hMf i hσ0 z).trans (mul_le_mul_of_nonneg_left hexp1 hMi)
        rw [mul_one] at h1
        refine h1.trans (le_of_eq ?_)
        congr 2
        dsimp [p]; push_cast; ring
      _ = Msum * σ ^ p := by rw [← Finset.sum_mul]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ _ z _
    exact ((contDiff_pderivE (contDiff_heatKernel σ) α).differentiable (by simp) z).hasFDerivAt

lemma differentiable_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ : Fin 3) :
    Differentiable ℝ (oseenKernel a m ℓ τ) := by
  intro z
  unfold oseenKernel
  refine DifferentiableAt.add ?_
    (hasFDerivAt_integral_Ioi_pderivE_heatKernel hτ [a, m, ℓ] (by simp) z).differentiableAt
  by_cases ham : a = m
  · simp only [ham, ↓reduceIte]
    exact (contDiff_pderivE (contDiff_heatKernel τ) [ℓ]).differentiable (by simp) z
  · simp [ham]

lemma dx_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ i : Fin 3) (z : Space) :
    dx (oseenKernel a m ℓ τ) i z =
      (if a = m then pderivE [i, ℓ] (heatKernel τ) z else 0) +
        ∫ σ in Ioi τ, pderivE [i, a, m, ℓ] (heatKernel σ) z := by
  have h1 : DifferentiableAt ℝ
      (fun y => if a = m then pderivE [ℓ] (heatKernel τ) y else 0) z := by
    by_cases ham : a = m
    · simp only [ham, ↓reduceIte]
      exact (contDiff_pderivE (contDiff_heatKernel τ) [ℓ]).differentiable (by simp) z
    · simp [ham]
  have h2 := hasFDerivAt_integral_Ioi_pderivE_heatKernel hτ [a, m, ℓ] (by simp) z
  unfold oseenKernel
  rw [dx_add h1 h2.differentiableAt i]
  congr 1
  · by_cases ham : a = m
    · simp [ham, pderivE]
    · simp [ham, dx]
  · unfold dx
    rw [h2.fderiv]
    let eval_i : (Space →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (direction i)
    have hint_fderiv : Integrable (fun σ => fderiv ℝ (pderivE [a, m, ℓ] (heatKernel σ)) z)
        (volume.restrict (Ioi τ)) := by
      choose Mf hMf_pos hMf using fun j : Fin 3 => abs_pderivE_heatKernel_le (j :: [a, m, ℓ])
      let Msum : ℝ := ∑ j : Fin 3, Mf j
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (- (7 / 2 : ℝ)) < -1) hτ).const_mul Msum).mono'
        ?_ ?_
      · have hsum_eq : (fun σ : ℝ => fderiv ℝ (pderivE [a, m, ℓ] (heatKernel σ)) z) =
            fun σ : ℝ =>
              ((pderivE (0 :: [a, m, ℓ]) (heatKernel σ) z) •
                  (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ) +
                (pderivE (1 :: [a, m, ℓ]) (heatKernel σ) z) •
                  (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ)) +
                (pderivE (2 :: [a, m, ℓ]) (heatKernel σ) z) •
                  (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) := by
          ext σ v
          conv_lhs => arg 2; rw [space_eq_sum_direction v]
          rw [map_sum, Fin.sum_univ_three]
          simp [map_smul, pderivE_cons, dx, add_assoc]
          ring
        rw [hsum_eq]
        have hm : ∀ j : Fin 3, AEStronglyMeasurable
            (fun σ : ℝ => (pderivE (j :: [a, m, ℓ]) (heatKernel σ) z) •
              (EuclideanSpace.proj j : Space →L[ℝ] ℝ)) (volume.restrict (Ioi τ)) := fun j =>
          ((integrableOn_Ioi_pderivE_heatKernel hτ (j :: [a, m, ℓ]) (by simp) z).aestronglyMeasurable).smul_const _
        exact ((hm 0).add (hm 1)).add (hm 2)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
        have hσ0 : 0 < σ := hτ.trans hσ
        calc
          ‖fderiv ℝ (pderivE [a, m, ℓ] (heatKernel σ)) z‖ ≤
              ∑ j : Fin 3, |pderivE (j :: [a, m, ℓ]) (heatKernel σ) z| := by
            refine (clm_opNorm_le_sum_direction _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.norm_eq_abs]; rfl
          _ ≤ ∑ j : Fin 3, Mf j * σ ^ (- (7 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hexp1 : Real.exp (- (‖z‖ ^ 2 / (8 * σ))) ≤ 1 :=
              Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
            have hMj : 0 ≤ Mf j * σ ^ (- (((j :: [a, m, ℓ]).length : ℝ) + 3) / 2) :=
              mul_nonneg (hMf_pos j).le (Real.rpow_pos_of_pos hσ0 _).le
            have h1 := (hMf j hσ0 z).trans (mul_le_mul_of_nonneg_left hexp1 hMj)
            rw [mul_one] at h1
            refine h1.trans (le_of_eq ?_)
            congr 2; norm_num
          _ = Msum * σ ^ (- (7 / 2 : ℝ)) := by rw [← Finset.sum_mul]
    exact (eval_i.integral_comp_comm hint_fderiv).symm

lemma pderivE_heatKernel_comm_head (i j : Fin 3) (α : List (Fin 3)) (τ : ℝ) :
    pderivE (i :: j :: α) (heatKernel τ) = pderivE (j :: i :: α) (heatKernel τ) := by
  ext z
  rw [pderivE_heatKernel, pderivE_heatKernel]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hc : (i :: j :: α).count k = (j :: i :: α).count k :=
    (List.Perm.swap j i α).count_eq k
  rw [hc]

lemma sum_dx_oseenKernel_eq_zero {τ : ℝ} (hτ : 0 < τ) (m ℓ : Fin 3) (z : Space) :
    ∑ a : Fin 3, dx (oseenKernel a m ℓ τ) a z = 0 := by
  simp_rw [dx_oseenKernel hτ]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ a : Fin 3, if a = m then pderivE [a, ℓ] (heatKernel τ) z else 0) =
      pderivE [m, ℓ] (heatKernel τ) z := by
    simp
  rw [hfirst]
  have hint : ∀ a : Fin 3,
      IntegrableOn (fun σ => pderivE [a, a, m, ℓ] (heatKernel σ) z) (Ioi τ) :=
    fun a => integrableOn_Ioi_pderivE_heatKernel hτ [a, a, m, ℓ] (by simp) z
  have hsum_int_eq :
      (∑ a : Fin 3, ∫ σ in Ioi τ, pderivE [a, a, m, ℓ] (heatKernel σ) z) =
        ∫ σ in Ioi τ, lap (pderivE [m, ℓ] (heatKernel σ)) z := by
    have h01 : IntegrableOn
        (fun σ => pderivE [0, 0, m, ℓ] (heatKernel σ) z +
          pderivE [1, 1, m, ℓ] (heatKernel σ) z) (Ioi τ) :=
      (hint 0).add (hint 1)
    rw [Fin.sum_univ_three, ← integral_add (hint 0) (hint 1),
      ← integral_add h01 (hint 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
    unfold lap; rw [Fin.sum_univ_three]; rfl
  rw [hsum_int_eq]
  rcases abs_pderivE_heatKernel_le [m, ℓ] with ⟨M, hM_pos, hM⟩
  have hderiv : ∀ σ ∈ Ici τ,
      HasDerivAt (fun s => pderivE [m, ℓ] (heatKernel s) z)
        (lap (pderivE [m, ℓ] (heatKernel σ)) z) σ :=
    fun σ hσ => hasDerivAt_pderivE_heatKernel_time (hτ.trans_le hσ) [m, ℓ] z
  have hlap_int : IntegrableOn (fun σ => lap (pderivE [m, ℓ] (heatKernel σ)) z) (Ioi τ) := by
    have hlap_eq : (fun σ : ℝ => lap (pderivE [m, ℓ] (heatKernel σ)) z) =
        fun σ : ℝ => (pderivE [0, 0, m, ℓ] (heatKernel σ) z +
          pderivE [1, 1, m, ℓ] (heatKernel σ) z) +
          pderivE [2, 2, m, ℓ] (heatKernel σ) z := by
      ext σ; unfold lap; rw [Fin.sum_univ_three]; rfl
    rw [hlap_eq]
    exact ((hint 0).add (hint 1)).add (hint 2)
  have htend : Tendsto (fun s => pderivE [m, ℓ] (heatKernel s) z) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ => M * s ^ (- (5 / 2 : ℝ))) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      rw [Real.norm_eq_abs]
      have hexp1 : Real.exp (- (‖z‖ ^ 2 / (8 * s))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have hMs : 0 ≤ M * s ^ (- ((([m, ℓ] : List (Fin 3)).length : ℝ) + 3) / 2) :=
        mul_nonneg hM_pos.le (Real.rpow_pos_of_pos hs _).le
      have h1 := (hM hs z).trans (mul_le_mul_of_nonneg_left hexp1 hMs)
      rw [mul_one] at h1
      refine h1.trans (le_of_eq ?_)
      congr 2; norm_num
    · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).const_mul M
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hlap_int htend]
  ring

/-! ### 2.5. Weighted `L¹` and translation-difference bounds for `oseenKernel` -/

lemma integrable_prod_Ioi_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ)
    (α : List (Fin 3)) (hα : 3 ≤ α.length) :
    Integrable (fun p : ℝ × Space => pderivE α (heatKernel p.1) p.2)
      ((volume.restrict (Ioi τ)).prod volume) := by
  rcases abs_pderivE_heatKernel_le α with ⟨M, hM_pos, hM⟩
  have hmeas : AEStronglyMeasurable (fun p : ℝ × Space => pderivE α (heatKernel p.1) p.2)
      ((volume.restrict (Ioi τ)).prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × Space => pderivE α (heatKernel p.1) p.2)
        (Ioi (0 : ℝ) ×ˢ univ) := by
      have h3 : (fun p : ℝ × Space => pderivE α (heatKernel p.1) p.2) = fun p =>
          (iteratedDeriv (α.count 0) (heat1D p.1) (p.2 0) *
            iteratedDeriv (α.count 1) (heat1D p.1) (p.2 1)) *
            iteratedDeriv (α.count 2) (heat1D p.1) (p.2 2) := by
        ext p; rw [pderivE_heatKernel, Fin.prod_univ_three, mul_assoc]
      rw [h3]
      have hcoord : ∀ j : Fin 3, ContinuousOn
          (fun p : ℝ × Space => iteratedDeriv (α.count j) (heat1D p.1) (p.2 j))
          (Ioi (0 : ℝ) ×ˢ univ) := by
        intro j
        refine ContinuousOn.congr (f := fun p : ℝ × Space =>
            (4 * Real.pi) ^ (- (1 / 2 : ℝ)) * p.1 ^ (- ((α.count j : ℝ) + 1) / 2) *
              (hermitePoly (α.count j)).eval (p.1 ^ (- (1 / 2 : ℝ)) * p.2 j) *
              Real.exp (- ((p.2 j) ^ 2 / (4 * p.1)))) ?_ fun p hp =>
          iteratedDeriv_heat1D hp.1 (α.count j) (p.2 j)
        have h_p1_pos : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set Space), p.1 ≠ 0 :=
          fun p hp => ( Set.mem_Ioi.1 hp.1 ).ne'
        have hc_rpow1 : ContinuousOn (fun p : ℝ × Space => p.1 ^ (- ((α.count j : ℝ) + 1) / 2))
            (Ioi (0 : ℝ) ×ˢ univ) :=
          continuousOn_fst.rpow_const fun p hp => Or.inl (h_p1_pos p hp)
        have hc_rpow2 : ContinuousOn (fun p : ℝ × Space => p.1 ^ (- (1 / 2 : ℝ)))
            (Ioi (0 : ℝ) ×ˢ univ) :=
          continuousOn_fst.rpow_const fun p hp => Or.inl (h_p1_pos p hp)
        have hc_pj : ContinuousOn (fun p : ℝ × Space => p.2 j) (Ioi (0 : ℝ) ×ˢ univ) :=
          ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn
        have hc_poly : ContinuousOn (fun p : ℝ × Space =>
            (hermitePoly (α.count j)).eval (p.1 ^ (- (1 / 2 : ℝ)) * p.2 j))
            (Ioi (0 : ℝ) ×ˢ univ) :=
          (hermitePoly (α.count j)).continuous.comp_continuousOn (hc_rpow2.mul hc_pj)
        have hc_exp : ContinuousOn (fun p : ℝ × Space =>
            Real.exp (- ((p.2 j) ^ 2 / (4 * p.1)))) (Ioi (0 : ℝ) ×ˢ univ) :=
          Real.continuous_exp.comp_continuousOn
            (((hc_pj.pow 2).div (continuousOn_const.mul continuousOn_fst) fun p hp =>
              mul_ne_zero (by norm_num) (h_p1_pos p hp)).neg)
        exact ((continuousOn_const.mul hc_rpow1).mul hc_poly).mul hc_exp
      exact ((hcoord 0).mul (hcoord 1)).mul (hcoord 2)
    have hsub : Ioi τ ×ˢ (univ : Set Space) ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      prod_mono (Ioi_subset_Ioi hτ.le) Subset.rfl
    have hopen : MeasurableSet (Ioi τ ×ˢ (univ : Set Space)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hae := (hcont.mono hsub).aestronglyMeasurable (μ := volume.prod volume) hopen
    simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hae
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    exact integrable_pderivE_heatKernel (hτ.trans hσ) α
  · have hnorm_eq : ∀ σ ∈ Ioi τ,
        (∫ z : Space, ‖pderivE α (heatKernel σ) z‖) =
          (∫ w : Space, |pderivE α (heatKernel 1) w|) * σ ^ (- (α.length : ℝ) / 2) := by
      intro σ hσ
      simp_rw [Real.norm_eq_abs]
      rw [integral_abs_pderivE_heatKernel_eq (hτ.trans hσ) α, mul_comm]
    have hlt : - (α.length : ℝ) / 2 < -1 := by
      have h3 : (3 : ℝ) ≤ (α.length : ℝ) := by exact_mod_cast hα
      linarith
    have hdom : IntegrableOn
        (fun σ : ℝ => (∫ w : Space, |pderivE α (heatKernel 1) w|) * σ ^ (- (α.length : ℝ) / 2))
        (Ioi τ) :=
      (integrableOn_Ioi_rpow_of_lt hlt hτ).const_mul _
    exact IntegrableOn.congr_fun hdom (fun σ hσ => (hnorm_eq σ hσ).symm) measurableSet_Ioi

lemma integrable_prod_Ioi_rpow_half_pderivE_heatKernel {τ : ℝ} (hτ : 0 < τ)
    (α : List (Fin 3)) (hα : 3 ≤ α.length) :
    Integrable (fun p : ℝ × Space => ‖p.2‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel p.1) p.2|)
      ((volume.restrict (Ioi τ)).prod volume) := by
  have hbase := integrable_prod_Ioi_pderivE_heatKernel hτ α hα
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × Space => ‖p.2‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel p.1) p.2|)
      ((volume.restrict (Ioi τ)).prod volume) := by
    have hc1 : Continuous (fun p : ℝ × Space => ‖p.2‖ ^ (1 / 2 : ℝ)) :=
      (continuous_norm.comp continuous_snd).rpow_const fun _ => Or.inr (by norm_num)
    exact hc1.aestronglyMeasurable.mul hbase.aestronglyMeasurable.norm
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    exact integrable_rpow_half_pderivE_heatKernel (hτ.trans hσ) α
  · have hnorm_eq : ∀ σ ∈ Ioi τ,
        (∫ z : Space, ‖‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel σ) z|‖) =
          (∫ w : Space, ‖w‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel 1) w|) *
            σ ^ (- ((α.length : ℝ) - 1 / 2) / 2) := by
      intro σ hσ
      have hcongr : (fun z : Space => ‖‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel σ) z|‖) =
          fun z : Space => ‖z‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel σ) z| := by
        ext z; exact Real.norm_of_nonneg (by positivity)
      rw [hcongr, integral_rpow_half_abs_pderivE_heatKernel_eq (hτ.trans hσ) α, mul_comm]
    have hlt : - ((α.length : ℝ) - 1 / 2) / 2 < -1 := by
      have h3 : (3 : ℝ) ≤ (α.length : ℝ) := by exact_mod_cast hα
      linarith
    have hdom : IntegrableOn
        (fun σ : ℝ => (∫ w : Space, ‖w‖ ^ (1 / 2 : ℝ) * |pderivE α (heatKernel 1) w|) *
          σ ^ (- ((α.length : ℝ) - 1 / 2) / 2)) (Ioi τ) :=
      (integrableOn_Ioi_rpow_of_lt hlt hτ).const_mul _
    exact IntegrableOn.congr_fun hdom (fun σ hσ => (hnorm_eq σ hσ).symm) measurableSet_Ioi

lemma integrable_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ : Fin 3) :
    Integrable (oseenKernel a m ℓ τ) := by
  unfold oseenKernel
  refine Integrable.add ?_
    (integrable_prod_Ioi_pderivE_heatKernel hτ [a, m, ℓ] (by simp)).integral_prod_right
  by_cases ham : a = m
  · simp only [ham, ↓reduceIte]; exact integrable_pderivE_heatKernel hτ [ℓ]
  · simp only [ham, ↓reduceIte]; exact integrable_zero _ _ _

lemma integrable_dx_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ i : Fin 3) :
    Integrable (dx (oseenKernel a m ℓ τ) i) := by
  have heq : dx (oseenKernel a m ℓ τ) i = fun z =>
      (if a = m then pderivE [i, ℓ] (heatKernel τ) z else 0) +
        ∫ σ in Ioi τ, pderivE [i, a, m, ℓ] (heatKernel σ) z := by
    ext z; exact dx_oseenKernel hτ a m ℓ i z
  rw [heq]
  refine Integrable.add ?_
    (integrable_prod_Ioi_pderivE_heatKernel hτ [i, a, m, ℓ] (by simp)).integral_prod_right
  by_cases ham : a = m
  · simp only [ham, ↓reduceIte]; exact integrable_pderivE_heatKernel hτ [i, ℓ]
  · simp only [ham, ↓reduceIte]; exact integrable_zero _ _ _

lemma integral_dx_oseenKernel_eq_zero {τ : ℝ} (hτ : 0 < τ) (a m ℓ i : Fin 3) :
    ∫ z : Space, dx (oseenKernel a m ℓ τ) i z = 0 :=
  integral_dx_eq_zero (differentiable_oseenKernel hτ a m ℓ)
    (integrable_oseenKernel hτ a m ℓ) i (integrable_dx_oseenKernel hτ a m ℓ i)

lemma oseenKernel_L1_bound (a m ℓ : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ →
      ∫ z : Space, |oseenKernel a m ℓ τ z| ≤ C * τ ^ (- (1 / 2 : ℝ)) := by
  let C1 : ℝ := ∫ w : Space, |pderivE [ℓ] (heatKernel 1) w|
  let C3 : ℝ := ∫ w : Space, |pderivE [a, m, ℓ] (heatKernel 1) w|
  have hC1_nn : 0 ≤ C1 := integral_nonneg fun _ => abs_nonneg _
  have hC3_nn : 0 ≤ C3 := integral_nonneg fun _ => abs_nonneg _
  refine ⟨1 + C1 + 2 * C3, by positivity, fun {τ} hτ => ?_⟩
  have hprod := integrable_prod_Ioi_pderivE_heatKernel hτ [a, m, ℓ] (by simp)
  have hpoint : ∀ z : Space, |oseenKernel a m ℓ τ z| ≤
      |pderivE [ℓ] (heatKernel τ) z| +
        ∫ σ in Ioi τ, |pderivE [a, m, ℓ] (heatKernel σ) z| := by
    intro z
    unfold oseenKernel
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases ham : a = m <;> simp [ham]
    · simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun σ : ℝ => pderivE [a, m, ℓ] (heatKernel σ) z)
  have hint_lhs : Integrable (fun z => |oseenKernel a m ℓ τ z|) :=
    (integrable_oseenKernel hτ a m ℓ).abs
  have hint_rhs1 : Integrable (fun z => |pderivE [ℓ] (heatKernel τ) z|) :=
    (integrable_pderivE_heatKernel hτ [ℓ]).abs
  have hint_rhs2 : Integrable (fun z => ∫ σ in Ioi τ, |pderivE [a, m, ℓ] (heatKernel σ) z|) := by
    simpa [Real.norm_eq_abs] using hprod.norm.integral_prod_right
  calc
    ∫ z : Space, |oseenKernel a m ℓ τ z| ≤
        (∫ z : Space, |pderivE [ℓ] (heatKernel τ) z|) +
          ∫ z : Space, ∫ σ in Ioi τ, |pderivE [a, m, ℓ] (heatKernel σ) z| := by
      rw [← integral_add hint_rhs1 hint_rhs2]
      exact integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hpoint
    _ = C1 * τ ^ (- (1 / 2 : ℝ)) +
          ∫ σ in Ioi τ, ∫ z : Space, |pderivE [a, m, ℓ] (heatKernel σ) z| := by
      congr 1
      · have heq := integral_abs_pderivE_heatKernel_eq hτ [ℓ]
        have hlen : (- (([ℓ] : List (Fin 3)).length : ℝ) / 2) = - (1 / 2 : ℝ) := by norm_num
        rw [hlen, mul_comm] at heq
        exact heq
      · simpa [Real.norm_eq_abs] using (integral_integral_swap hprod.norm).symm
    _ = C1 * τ ^ (- (1 / 2 : ℝ)) + ∫ σ in Ioi τ, C3 * σ ^ (- (3 / 2 : ℝ)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
      have heq := integral_abs_pderivE_heatKernel_eq (hτ.trans hσ) [a, m, ℓ]
      have hlen : (- (([a, m, ℓ] : List (Fin 3)).length : ℝ) / 2) = - (3 / 2 : ℝ) := by norm_num
      rw [hlen, mul_comm] at heq
      exact heq
    _ = (C1 + 2 * C3) * τ ^ (- (1 / 2 : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hτ]
      have hexp : (- (3 / 2 : ℝ) + 1) = - (1 / 2 : ℝ) := by norm_num
      rw [hexp]
      ring
    _ ≤ (1 + C1 + 2 * C3) * τ ^ (- (1 / 2 : ℝ)) := by
      gcongr; linarith

lemma dx_oseenKernel_L1_bound (a m ℓ i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ →
      ∫ z : Space, |dx (oseenKernel a m ℓ τ) i z| ≤ C * τ ^ (- (1 : ℝ)) := by
  let C2 : ℝ := ∫ w : Space, |pderivE [i, ℓ] (heatKernel 1) w|
  let C4 : ℝ := ∫ w : Space, |pderivE [i, a, m, ℓ] (heatKernel 1) w|
  have hC2_nn : 0 ≤ C2 := integral_nonneg fun _ => abs_nonneg _
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun _ => abs_nonneg _
  refine ⟨1 + C2 + C4, by positivity, fun {τ} hτ => ?_⟩
  have hprod := integrable_prod_Ioi_pderivE_heatKernel hτ [i, a, m, ℓ] (by simp)
  have hpoint : ∀ z : Space, |dx (oseenKernel a m ℓ τ) i z| ≤
      |pderivE [i, ℓ] (heatKernel τ) z| +
        ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
    intro z
    rw [dx_oseenKernel hτ]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases ham : a = m <;> simp [ham]
    · simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun σ : ℝ => pderivE [i, a, m, ℓ] (heatKernel σ) z)
  have hint_lhs : Integrable (fun z => |dx (oseenKernel a m ℓ τ) i z|) :=
    (integrable_dx_oseenKernel hτ a m ℓ i).abs
  have hint_rhs1 : Integrable (fun z => |pderivE [i, ℓ] (heatKernel τ) z|) :=
    (integrable_pderivE_heatKernel hτ [i, ℓ]).abs
  have hint_rhs2 : Integrable (fun z => ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z|) := by
    simpa [Real.norm_eq_abs] using hprod.norm.integral_prod_right
  calc
    ∫ z : Space, |dx (oseenKernel a m ℓ τ) i z| ≤
        (∫ z : Space, |pderivE [i, ℓ] (heatKernel τ) z|) +
          ∫ z : Space, ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      rw [← integral_add hint_rhs1 hint_rhs2]
      exact integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hpoint
    _ = C2 * τ ^ (- (1 : ℝ)) +
          ∫ σ in Ioi τ, ∫ z : Space, |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      congr 1
      · have heq := integral_abs_pderivE_heatKernel_eq hτ [i, ℓ]
        have hlen : (- (([i, ℓ] : List (Fin 3)).length : ℝ) / 2) = - (1 : ℝ) := by norm_num
        rw [hlen, mul_comm] at heq
        exact heq
      · simpa [Real.norm_eq_abs] using (integral_integral_swap hprod.norm).symm
    _ = C2 * τ ^ (- (1 : ℝ)) + ∫ σ in Ioi τ, C4 * σ ^ (- (2 : ℝ)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
      have heq := integral_abs_pderivE_heatKernel_eq (hτ.trans hσ) [i, a, m, ℓ]
      have hlen : (- (([i, a, m, ℓ] : List (Fin 3)).length : ℝ) / 2) = - (2 : ℝ) := by norm_num
      rw [hlen, mul_comm] at heq
      exact heq
    _ = (C2 + C4) * τ ^ (- (1 : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hτ]
      have hexp : (- (2 : ℝ) + 1) = - (1 : ℝ) := by norm_num
      rw [hexp]
      ring
    _ ≤ (1 + C2 + C4) * τ ^ (- (1 : ℝ)) := by
      gcongr; linarith

lemma integrable_rpow_half_dx_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ i : Fin 3) :
    Integrable (fun z : Space => ‖z‖ ^ (1 / 2 : ℝ) * |dx (oseenKernel a m ℓ τ) i z|) := by
  have hprod := integrable_prod_Ioi_rpow_half_pderivE_heatKernel hτ [i, a, m, ℓ] (by simp)
  have hrhs1 := integrable_rpow_half_pderivE_heatKernel hτ [i, ℓ]
  have hrhs2 := hprod.integral_prod_right
  refine (hrhs1.add hrhs2).mono' ?_ ?_
  · have hc1 : Continuous (fun z : Space => ‖z‖ ^ (1 / 2 : ℝ)) :=
      continuous_norm.rpow_const fun _ => Or.inr (by norm_num)
    exact hc1.aestronglyMeasurable.mul (integrable_dx_oseenKernel hτ a m ℓ i).abs.aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity), dx_oseenKernel hτ]
    have h1 : |((if a = m then pderivE [i, ℓ] (heatKernel τ) z else 0) +
        ∫ σ in Ioi τ, pderivE [i, a, m, ℓ] (heatKernel σ) z)| ≤
        |pderivE [i, ℓ] (heatKernel τ) z| +
          ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases ham : a = m <;> simp [ham]
      · simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun σ : ℝ => pderivE [i, a, m, ℓ] (heatKernel σ) z)
    calc
      ‖z‖ ^ (1 / 2 : ℝ) * |_ + _| ≤
          ‖z‖ ^ (1 / 2 : ℝ) * (|pderivE [i, ℓ] (heatKernel τ) z| +
            ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, ℓ] (heatKernel τ) z| +
            ∫ σ in Ioi τ, ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
        rw [mul_add, ← integral_const_mul]

lemma dx_oseenKernel_weighted_L1_bound (a m ℓ i : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ →
      ∫ z : Space, ‖z‖ ^ (1 / 2 : ℝ) * |dx (oseenKernel a m ℓ τ) i z| ≤
        C * τ ^ (- (3 / 4 : ℝ)) := by
  let C2 : ℝ := ∫ w : Space, ‖w‖ ^ (1 / 2 : ℝ) * |pderivE [i, ℓ] (heatKernel 1) w|
  let C4 : ℝ := ∫ w : Space, ‖w‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel 1) w|
  have hC2_nn : 0 ≤ C2 := integral_nonneg fun _ => by positivity
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun _ => by positivity
  refine ⟨1 + C2 + (4 / 3 : ℝ) * C4, by positivity, fun {τ} hτ => ?_⟩
  have hprod := integrable_prod_Ioi_rpow_half_pderivE_heatKernel hτ [i, a, m, ℓ] (by simp)
  have hint_lhs := integrable_rpow_half_dx_oseenKernel hτ a m ℓ i
  have hint_rhs1 := integrable_rpow_half_pderivE_heatKernel hτ [i, ℓ]
  have hint_rhs2 := hprod.integral_prod_right
  have hpoint : ∀ z : Space,
      ‖z‖ ^ (1 / 2 : ℝ) * |dx (oseenKernel a m ℓ τ) i z| ≤
        ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, ℓ] (heatKernel τ) z| +
          ∫ σ in Ioi τ, ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
    intro z
    rw [dx_oseenKernel hτ]
    have h1 : |((if a = m then pderivE [i, ℓ] (heatKernel τ) z else 0) +
        ∫ σ in Ioi τ, pderivE [i, a, m, ℓ] (heatKernel σ) z)| ≤
        |pderivE [i, ℓ] (heatKernel τ) z| +
          ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases ham : a = m <;> simp [ham]
      · simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun σ : ℝ => pderivE [i, a, m, ℓ] (heatKernel σ) z)
    calc
      ‖z‖ ^ (1 / 2 : ℝ) * |_ + _| ≤
          ‖z‖ ^ (1 / 2 : ℝ) * (|pderivE [i, ℓ] (heatKernel τ) z| +
            ∫ σ in Ioi τ, |pderivE [i, a, m, ℓ] (heatKernel σ) z|) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, ℓ] (heatKernel τ) z| +
            ∫ σ in Ioi τ, ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
        rw [mul_add, ← integral_const_mul]
  calc
    ∫ z : Space, ‖z‖ ^ (1 / 2 : ℝ) * |dx (oseenKernel a m ℓ τ) i z| ≤
        (∫ z : Space, ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, ℓ] (heatKernel τ) z|) +
          ∫ z : Space, ∫ σ in Ioi τ,
            ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      rw [← integral_add hint_rhs1 hint_rhs2]
      exact integral_mono hint_lhs (hint_rhs1.add hint_rhs2) hpoint
    _ = C2 * τ ^ (- (3 / 4 : ℝ)) +
          ∫ σ in Ioi τ, ∫ z : Space,
            ‖z‖ ^ (1 / 2 : ℝ) * |pderivE [i, a, m, ℓ] (heatKernel σ) z| := by
      congr 1
      · have heq := integral_rpow_half_abs_pderivE_heatKernel_eq hτ [i, ℓ]
        have hlen : (- ((([i, ℓ] : List (Fin 3)).length : ℝ) - 1 / 2) / 2) = - (3 / 4 : ℝ) := by
          norm_num
        rw [hlen, mul_comm] at heq
        exact heq
      · exact (integral_integral_swap hprod).symm
    _ = C2 * τ ^ (- (3 / 4 : ℝ)) + ∫ σ in Ioi τ, C4 * σ ^ (- (7 / 4 : ℝ)) := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ => ?_
      have heq := integral_rpow_half_abs_pderivE_heatKernel_eq (hτ.trans hσ) [i, a, m, ℓ]
      have hlen : (- ((([i, a, m, ℓ] : List (Fin 3)).length : ℝ) - 1 / 2) / 2) =
          - (7 / 4 : ℝ) := by norm_num
      rw [hlen, mul_comm] at heq
      exact heq
    _ = (C2 + (4 / 3 : ℝ) * C4) * τ ^ (- (3 / 4 : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hτ]
      have hexp : (- (7 / 4 : ℝ) + 1) = - (3 / 4 : ℝ) := by norm_num
      rw [hexp]
      ring
    _ ≤ (1 + C2 + (4 / 3 : ℝ) * C4) * τ ^ (- (3 / 4 : ℝ)) := by
      gcongr; linarith

lemma continuous_dx_oseenKernel {τ : ℝ} (hτ : 0 < τ) (a m ℓ i : Fin 3) :
    Continuous (dx (oseenKernel a m ℓ τ) i) := by
  have heq : dx (oseenKernel a m ℓ τ) i = fun z =>
      (if a = m then pderivE [i, ℓ] (heatKernel τ) z else 0) +
        ∫ σ in Ioi τ, pderivE [i, a, m, ℓ] (heatKernel σ) z := by
    ext z; exact dx_oseenKernel hτ a m ℓ i z
  rw [heq]
  refine Continuous.add ?_ ?_
  · by_cases ham : a = m
    · simp only [ham, ↓reduceIte]
      exact (contDiff_pderivE (contDiff_heatKernel τ) [i, ℓ]).continuous
    · simp only [ham, ↓reduceIte]
      exact continuous_const
  · rw [continuous_iff_continuousAt]
    intro z
    exact (hasFDerivAt_integral_Ioi_pderivE_heatKernel hτ [i, a, m, ℓ] (by simp) z).continuousAt

lemma oseenKernel_translate_L1_bound (a m ℓ : Fin 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {τ : ℝ}, 0 < τ → ∀ h : Space,
      ∫ z : Space, |oseenKernel a m ℓ τ (z + h) - oseenKernel a m ℓ τ z| ≤
        C * ‖h‖ ^ (1 / 2 : ℝ) * τ ^ (- (3 / 4 : ℝ)) := by
  rcases oseenKernel_L1_bound a m ℓ with ⟨C0, hC0_pos, hC0⟩
  choose C1 hC1_pos hC1 using fun i : Fin 3 => dx_oseenKernel_L1_bound a m ℓ i
  let C1sum : ℝ := ∑ i : Fin 3, C1 i
  have hC1sum_pos : 0 < C1sum := Finset.sum_pos (fun i _ => hC1_pos i) Finset.univ_nonempty
  refine ⟨Real.sqrt (2 * C0 * C1sum) + 1, by positivity, fun {τ} hτ h => ?_⟩
  set K := oseenKernel a m ℓ τ
  have hK_int : Integrable K := integrable_oseenKernel hτ a m ℓ
  have hKh_int : Integrable (fun z => K (z + h)) := hK_int.comp_add_right h
  have hdiff_int : Integrable (fun z => |K (z + h) - K z|) := (hKh_int.sub hK_int).abs
  set I : ℝ := ∫ z : Space, |K (z + h) - K z|
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  -- First bound: I ≤ 2 * C0 * τ^(-1/2)
  have hbound1 : I ≤ 2 * C0 * τ ^ (- (1 / 2 : ℝ)) := by
    calc
      I ≤ ∫ z : Space, (|K (z + h)| + |K z|) := by
        refine integral_mono hdiff_int (hKh_int.abs.add hK_int.abs) fun z => ?_
        simpa [sub_eq_add_neg] using abs_sub (K (z + h)) (K z)
      _ = (∫ z : Space, |K (z + h)|) + ∫ z : Space, |K z| :=
        integral_add hKh_int.abs hK_int.abs
      _ = 2 * ∫ z : Space, |K z| := by
        rw [integral_add_right_eq_self (fun z : Space => |K z|) h, two_mul]
      _ ≤ 2 * (C0 * τ ^ (- (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (hC0 hτ) zero_le_two
      _ = 2 * C0 * τ ^ (- (1 / 2 : ℝ)) := by ring
  -- Second bound: I ≤ C1sum * ‖h‖ * τ^(-1)
  have hbound2 : I ≤ C1sum * ‖h‖ * τ ^ (- (1 : ℝ)) := by
    have hK_diff : Differentiable ℝ K := differentiable_oseenKernel hτ a m ℓ
    have hpoint : ∀ z : Space,
        |K (z + h) - K z| ≤ ‖h‖ * ∫ θ in Ioc (0 : ℝ) 1, ∑ i : Fin 3, |dx K i (z + θ • h)| := by
      intro z
      let φ : ℝ → ℝ := fun θ => K (z + θ • h)
      have hφ_deriv : ∀ θ : ℝ, HasDerivAt φ (fderiv ℝ K (z + θ • h) h) θ := by
        intro θ
        have hline : HasDerivAt (fun s : ℝ => z + s • h) h θ := by
          simpa using ((hasDerivAt_id θ).smul_const h).const_add z
        exact (hK_diff (z + θ • h)).hasFDerivAt.comp_hasDerivAt θ hline
      have hderiv_cont : Continuous (fun θ : ℝ => fderiv ℝ K (z + θ • h) h) := by
        have hrew : (fun θ : ℝ => fderiv ℝ K (z + θ • h) h) =
            fun θ : ℝ => ((h 0) * dx K 0 (z + θ • h) + (h 1) * dx K 1 (z + θ • h)) +
              (h 2) * dx K 2 (z + θ • h) := by
          ext θ
          conv_lhs => arg 2; rw [space_eq_sum_direction h]
          rw [map_sum, Fin.sum_univ_three]
          simp [map_smul, dx, add_assoc]
        rw [hrew]
        have hc : ∀ i : Fin 3, Continuous (fun θ : ℝ => (h i) * dx K i (z + θ • h)) := fun i =>
          continuous_const.mul ((continuous_dx_oseenKernel hτ a m ℓ i).comp
            (continuous_const.add (continuous_id.smul continuous_const)))
        exact ((hc 0).add (hc 1)).add (hc 2)
      have hftc : ∫ θ in (0 : ℝ)..1, fderiv ℝ K (z + θ • h) h = K (z + h) - K z := by
        have := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
          (f := φ) (fun θ _ => (hφ_deriv θ).differentiableAt)
          (by simpa [funext fun θ => (hφ_deriv θ).deriv] using hderiv_cont.intervalIntegrable 0 1)
        simpa [φ, funext fun θ => (hφ_deriv θ).deriv] using this
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
      have hint_sum : IntegrableOn (fun θ : ℝ => ∑ i : Fin 3, |dx K i (z + θ • h)|) (Ioc 0 1) := by
        have hc_sum : Continuous (fun θ : ℝ => ∑ i : Fin 3, |dx K i (z + θ • h)|) := by
          have hc : ∀ i : Fin 3, Continuous (fun θ : ℝ => |dx K i (z + θ • h)|) := fun i =>
            (continuous_dx_oseenKernel hτ a m ℓ i).abs.comp
              (continuous_const.add (continuous_id.smul continuous_const))
          have h3 : (fun θ : ℝ => ∑ i : Fin 3, |dx K i (z + θ • h)|) =
              fun θ : ℝ => (|dx K 0 (z + θ • h)| + |dx K 1 (z + θ • h)|) +
                |dx K 2 (z + θ • h)| := by
            ext θ; simp [Fin.sum_univ_three, add_assoc]
          rw [h3]; exact ((hc 0).add (hc 1)).add (hc 2)
        exact hc_sum.integrableOn_Ioc
      calc
        |∫ θ in Ioc (0 : ℝ) 1, fderiv ℝ K (z + θ • h) h| ≤
            ∫ θ in Ioc (0 : ℝ) 1, |fderiv ℝ K (z + θ • h) h| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun θ : ℝ => fderiv ℝ K (z + θ • h) h)
        _ ≤ ∫ θ in Ioc (0 : ℝ) 1, ‖h‖ * ∑ i : Fin 3, |dx K i (z + θ • h)| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hint_sum.const_mul ‖h‖) (Eventually.of_forall fun θ => ?_)
          calc
            |fderiv ℝ K (z + θ • h) h| ≤ ‖fderiv ℝ K (z + θ • h)‖ * ‖h‖ := by
              simpa [Real.norm_eq_abs] using (fderiv ℝ K (z + θ • h)).le_opNorm h
            _ ≤ (∑ i : Fin 3, |dx K i (z + θ • h)|) * ‖h‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
              refine (clm_opNorm_le_sum_direction _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Real.norm_eq_abs]; rfl
            _ = ‖h‖ * ∑ i : Fin 3, |dx K i (z + θ • h)| := mul_comm _ _
        _ = ‖h‖ * ∫ θ in Ioc (0 : ℝ) 1, ∑ i : Fin 3, |dx K i (z + θ • h)| :=
          integral_const_mul _ _
    have hprod_dx : ∀ i : Fin 3,
        Integrable (fun p : ℝ × Space => |dx K i (p.2 + p.1 • h)|)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      intro i
      have hmeas : AEStronglyMeasurable (fun p : ℝ × Space => |dx K i (p.2 + p.1 • h)|)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
        ((continuous_dx_oseenKernel hτ a m ℓ i).abs.comp
          (continuous_snd.add (continuous_fst.smul continuous_const))).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun θ =>
        ((integrable_dx_oseenKernel hτ a m ℓ i).comp_add_right (θ • h)).abs, ?_⟩
      have hconst : (fun θ : ℝ => ∫ z : Space, ‖|dx K i (z + θ • h)|‖) =
          fun _ => ∫ z : Space, |dx K i z| := by
        ext θ
        simp_rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact integral_add_right_eq_self (fun z : Space => |dx K i z|) (θ • h)
      rw [hconst]
      exact integrableOn_const (by simp)
    have hprod_sum : Integrable (fun p : ℝ × Space => ∑ i : Fin 3, |dx K i (p.2 + p.1 • h)|)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have h3 : (fun p : ℝ × Space => ∑ i : Fin 3, |dx K i (p.2 + p.1 • h)|) =
          fun p : ℝ × Space => (|dx K 0 (p.2 + p.1 • h)| + |dx K 1 (p.2 + p.1 • h)|) +
            |dx K 2 (p.2 + p.1 • h)| := by
        ext p; simp [Fin.sum_univ_three, add_assoc]
      rw [h3]
      exact ((hprod_dx 0).add (hprod_dx 1)).add (hprod_dx 2)
    calc
      I ≤ ∫ z : Space, ‖h‖ * ∫ θ in Ioc (0 : ℝ) 1, ∑ i : Fin 3, |dx K i (z + θ • h)| :=
        integral_mono hdiff_int (hprod_sum.integral_prod_right.const_mul ‖h‖) hpoint
      _ = ‖h‖ * ∫ z : Space, ∫ θ in Ioc (0 : ℝ) 1, ∑ i : Fin 3, |dx K i (z + θ • h)| :=
        integral_const_mul _ _
      _ = ‖h‖ * ∫ θ in Ioc (0 : ℝ) 1, ∫ z : Space, ∑ i : Fin 3, |dx K i (z + θ • h)| := by
        rw [← integral_integral_swap hprod_sum]
      _ = ‖h‖ * ∫ θ in Ioc (0 : ℝ) 1, ∑ i : Fin 3, ∫ z : Space, |dx K i z| := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        have hi : ∀ i : Fin 3, Integrable (fun z : Space => |dx K i (z + θ • h)|) := fun i =>
          ((integrable_dx_oseenKernel hτ a m ℓ i).comp_add_right (θ • h)).abs
        have h01 : Integrable (fun z : Space =>
            |dx K 0 (z + θ • h)| + |dx K 1 (z + θ • h)|) := (hi 0).add (hi 1)
        have h3 : (fun z : Space => ∑ i : Fin 3, |dx K i (z + θ • h)|) =
            fun z : Space => (|dx K 0 (z + θ • h)| + |dx K 1 (z + θ • h)|) +
              |dx K 2 (z + θ • h)| := by
          ext z; simp [Fin.sum_univ_three, add_assoc]
        rw [h3, integral_add h01 (hi 2), integral_add (hi 0) (hi 1),
          Fin.sum_univ_three,
          integral_add_right_eq_self (fun z : Space => |dx K 0 z|) (θ • h),
          integral_add_right_eq_self (fun z : Space => |dx K 1 z|) (θ • h),
          integral_add_right_eq_self (fun z : Space => |dx K 2 z|) (θ • h), add_assoc]
      _ = ‖h‖ * ∑ i : Fin 3, ∫ z : Space, |dx K i z| := by
        rw [setIntegral_const, smul_eq_mul]
        have hvol : Measure.real (volume : Measure ℝ) (Ioc (0 : ℝ) 1) = 1 := by
          simp [Measure.real, Real.volume_Ioc]
        rw [hvol, one_mul]
      _ ≤ ‖h‖ * (C1sum * τ ^ (- (1 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg h)
        calc
          ∑ i : Fin 3, ∫ z : Space, |dx K i z| ≤ ∑ i : Fin 3, C1 i * τ ^ (- (1 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hC1 i hτ
          _ = C1sum * τ ^ (- (1 : ℝ)) := by rw [← Finset.sum_mul]
      _ = C1sum * ‖h‖ * τ ^ (- (1 : ℝ)) := by ring
  -- Geometric mean of hbound1 and hbound2
  have hsq : I ^ 2 ≤ (2 * C0 * C1sum) * ‖h‖ * τ ^ (- (3 / 2 : ℝ)) := by
    calc
      I ^ 2 = I * I := sq I
      _ ≤ (2 * C0 * τ ^ (- (1 / 2 : ℝ))) * (C1sum * ‖h‖ * τ ^ (- (1 : ℝ))) :=
        mul_le_mul hbound1 hbound2 hI_nn (by positivity)
      _ = (2 * C0 * C1sum) * ‖h‖ * (τ ^ (- (1 / 2 : ℝ)) * τ ^ (- (1 : ℝ))) := by ring
      _ = (2 * C0 * C1sum) * ‖h‖ * τ ^ (- (3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hτ]; congr 1; norm_num
  have hsqrt : I ≤ Real.sqrt ((2 * C0 * C1sum) * ‖h‖ * τ ^ (- (3 / 2 : ℝ))) := by
    rw [← Real.sqrt_sq hI_nn]
    exact Real.sqrt_le_sqrt hsq
  have hrhs_eq : Real.sqrt ((2 * C0 * C1sum) * ‖h‖ * τ ^ (- (3 / 2 : ℝ))) =
      Real.sqrt (2 * C0 * C1sum) * ‖h‖ ^ (1 / 2 : ℝ) * τ ^ (- (3 / 4 : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ‖h‖, Real.sqrt_eq_rpow (τ ^ (- (3 / 2 : ℝ))),
      ← Real.rpow_mul hτ.le]
    congr 2; norm_num
  rw [hrhs_eq] at hsqrt
  have hextra : 0 ≤ 1 * ‖h‖ ^ (1 / 2 : ℝ) * τ ^ (- (3 / 4 : ℝ)) := by positivity
  linarith

end CriticalFlow.Interior
