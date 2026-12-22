import BeyondFit.Margins
import BeyondFit.General
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

noncomputable def central := Phi 1.872 - Phi (-2)
noncomputable def cap64 := 64 * normZ.toReal⁻¹
noncomputable def beta4 := 6*Phi (-4)

theorem ref_slice_at (ρ : ℝ) {f d : Y → ℝ} (hf : Measurable f) {A : Set (Y × ℝ)}
    (ha : MeasurableSet A) (y : Y) (h : 0.0605 ≤ f y) (k : |d y| ≤ ρ*64) :
    central - 2*(ρ*cap64) ≤
      condP (-d) (mistake (1/32) (1/64) f A) y + condP d (mistake (1/32) (1/64) (-f) A) y := by
  let E := Prod.mk y ⁻¹' mistake (1/32) (1/64) f A
  let F := Prod.mk y ⁻¹' mistake (1/32) (1/64) (-f) A
  have u := shift_cap 0 (-d y) E ((mistake_ms _ _ hf ha).preimage measurable_prodMk_left)
  have v := shift_cap 0 (d y) F ((mistake_ms _ _ hf.neg ha).preimage measurable_prodMk_left)
  rw [zero_sub,neg_neg] at u
  rw [zero_sub,abs_neg] at v
  have g : (normal 0).real (Ioc (-2) 1.872) ≤ (normal 0).real E + (normal 0).real F := by
    apply le_trans _ (measureReal_union_le _ _)
    refine measureReal_mono ?_
    exact (Ioc_subset_Ioc (by norm_num : -((1:ℝ)/32)/(1/64) ≤ -2)
      (by linarith : (1.872:ℝ) ≤ (f y-1/32)/(1/64))).trans
      (dispute (1/32) (1/64) (f y) (by norm_num) (fun z => (y,z) ∈ A))
  rw [normal_interval _ _ _ (by norm_num),sub_zero,sub_zero] at g
  change central - 2*(ρ*cap64) ≤ (normal (-d y)).real E + (normal (d y)).real F
  unfold central cap64
  linarith [mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ normZ.toReal⁻¹)]

omit [MeasurableSpace Y] in
theorem cap_slice_at (ρ : ℝ) (f v d : Y → ℝ) (y : Y) (h : |v y-f y| ≤ ρ) :
    condP d (mistake (1/32) (1/64) f (callAbove (1/32) (1/64) v)) y ≤ ρ*cap64 := by
  apply (signed_slice _ _ (by norm_num) _ _ _ _).trans
  apply (Phi_lip _ _).trans
  rw [show (f y-1/32)/(1/64)-d y-((v y-1/32)/(1/64)-d y) = 64*(f y-v y) by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64),abs_sub_comm]
  unfold cap64
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ normZ.toReal⁻¹)]

def Good (Z : Draw Y) : Set Y := {y | |Z.u y| ≤ 4 ∧ |Z.v y| ≤ 4 ∧ |Z.w y| ≤ 4}

theorem good_mass (Z : Draw Y) (hu : MeasurePreserving Z.u μ (normal 0))
    (hv : MeasurePreserving Z.v μ (normal 0)) (hw : MeasurePreserving Z.w μ (normal 0)) :
    1-beta4 ≤ μ.real (Good Z) := by
  have g : ∀ f : Y → ℝ, MeasurePreserving f μ (normal 0) →
      μ.real {y | 4 < |f y|} ≤ beta4/3 := by
    intro f h
    have e : MeasurableSet {z : ℝ | 4 < |z|} := measurableSet_lt measurable_const continuous_abs.measurable
    exact (h.measureReal_preimage e.nullMeasurableSet).trans_le
      ((normal_tail 4).trans (by unfold beta4;linarith))
  have e := union_three μ _ _ _ (Good Z)ᶜ beta4 (by
    intro y hy; simp only [Good,mem_compl_iff,mem_ofPred_eq,mem_union,not_and] at *
    by_cases a : |Z.u y| ≤ 4
    · by_cases b : |Z.v y| ≤ 4
      · exact Or.inr (lt_of_not_ge (hy a b))
      · exact Or.inl (Or.inr (lt_of_not_ge b))
    · exact Or.inl (Or.inl (lt_of_not_ge a))) (g _ hu) (g _ hv) (g _ hw)
  have m : MeasurableSet (Good Z) :=
    (measurableSet_le (continuous_abs.measurable.comp Z.hu) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp Z.hv) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp Z.hw) measurable_const))
  rw [probReal_compl_eq_one_sub m] at e
  linarith

end BeyondFit
