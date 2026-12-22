import BeyondFit.PanelLaw
namespace BeyondFit
open MeasureTheory Set
variable {Y : Type} [MeasurableSpace Y]

def wrong (A U : Set Y) := (A \ U) ∪ (U \ A)

theorem P3_lower (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A U V : Set Y) :
    (P ⊓ Q).real (wrong U V) ≤ P.real (wrong A U)+Q.real (wrong A V) := by
  have : IsFiniteMeasure (P ⊓ Q) := ⟨lt_of_le_of_lt (Measure.le_iff'.mp inf_le_left univ)
    (measure_lt_top P univ)⟩
  have s : wrong U V ⊆ wrong A U ∪ wrong A V := by
    intro y
    simp only [wrong,mem_union,Set.mem_sdiff]
    tauto
  exact (measureReal_mono s).trans ((measureReal_union_le _ _).trans
    (add_le_add (ENNReal.toReal_mono (measure_ne_top P _) (Measure.le_iff'.mp inf_le_left _))
      (ENNReal.toReal_mono (measure_ne_top Q _) (Measure.le_iff'.mp inf_le_right _))))

theorem P3_attain (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U V H : Set Y) (hu : MeasurableSet U) (hv : MeasurableSet V) (hh : MeasurableSet H)
    (cut : ∀ D : Set Y, MeasurableSet D → (P ⊓ Q) D = P (D ∩ H) + Q (D ∩ Hᶜ)) :
    ∃ A, MeasurableSet A ∧ P.real (wrong A U)+Q.real (wrong A V) = (P ⊓ Q).real (wrong U V) := by
  let A := (V ∩ H) ∪ (U ∩ Hᶜ)
  refine ⟨A,(hv.inter hh).union (hu.inter hh.compl),?_⟩
  have a : wrong A U = wrong U V ∩ H := by
    ext y; simp only [wrong,A,mem_union,mem_inter_iff,Set.mem_sdiff,mem_compl_iff];tauto
  have b : wrong A V = wrong U V ∩ Hᶜ := by
    ext y; simp only [wrong,A,mem_union,mem_inter_iff,Set.mem_sdiff,mem_compl_iff];tauto
  rw [a,b,measureReal_def,measureReal_def,measureReal_def,
      cut (wrong U V) ((hu.diff hv).union (hv.diff hu)),ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem cut_density (ν : Measure Y) {f g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (D : Set Y) (hd : MeasurableSet D) :
    let H := {y | f y ≤ g y}
    let P := ν.withDensity (fun y => ENNReal.ofReal (f y))
    let Q := ν.withDensity (fun y => ENNReal.ofReal (g y))
    (P ⊓ Q) D = P (D ∩ H) + Q (D ∩ Hᶜ) := by
  intro H P Q
  have h : MeasurableSet H := measurableSet_le hf hg
  unfold P Q
  rw [minimum_measure ν hf hg,← measure_inter_add_sdiff D h,Set.sdiff_eq,
    withDensity_apply _ (hd.inter h),withDensity_apply _ (hd.inter h.compl),
    withDensity_apply _ (hd.inter h),withDensity_apply _ (hd.inter h.compl)]
  congr 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hd.inter h)] with y hy
    rw [min_eq_left (show f y ≤ g y from hy.2)]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hd.inter h.compl)] with y hy
    rw [min_eq_right (le_of_not_ge (show ¬ f y ≤ g y from hy.2))]

theorem panel_bayes {W : Type} [MeasurableSpace W] (B : Block Y) (C : Block W) (κ : ℝ)
    (U V : Set (Y × W)) (hu : MeasurableSet U) (hv : MeasurableSet V) :
    let P := trainingWorld B C (-(κ/2))
    let Q := trainingWorld B C (κ/2)
    ∃ A, MeasurableSet A ∧ P.real (wrong A U)+Q.real (wrong A V) = (P ⊓ Q).real (wrong U V) := by
  intro P Q
  have p : IsProbabilityMeasure P := by unfold P trainingWorld;infer_instance
  have q : IsProbabilityMeasure Q := by unfold Q trainingWorld;infer_instance
  have m : ∀ t, Measurable (fun y : Y × W => tilt t (B.coord y.1)) :=
    fun t => (tilt_meas _).comp (B.proj.measurable.comp measurable_fst)
  apply P3_attain P Q U V _ hu hv (measurableSet_le (m (-(κ/2))) (m (κ/2)))
  intro D hd
  have g : ∀ t, Measurable (fun y => ENNReal.ofReal (tilt t (B.coord y))) :=
    fun t => ((tilt_meas t).comp B.proj.measurable).ennreal_ofReal
  unfold P Q trainingWorld
  rw [B.shift (-(κ/2)),B.shift (κ/2),density_left _ _ (g _),density_left _ _ (g _)]
  exact cut_density _ (m _) (m _) _ hd

end BeyondFit
