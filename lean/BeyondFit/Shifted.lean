import BeyondFit.General
namespace BeyondFit
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section

def minNormal (m n : ℝ) := dx.withDensity (fun x => min (pdf m x) (pdf n x))

theorem minNormal_le (m n : ℝ) (S : Set ℝ) :
    minNormal m n S ≤ normal m S ∧ minNormal m n S ≤ normal n S := by
  unfold minNormal normal
  simp only [withDensity_apply']
  exact ⟨lintegral_mono (fun _ => min_le_left _ _),lintegral_mono (fun _ => min_le_right _ _)⟩

instance finite_minNormal (m n : ℝ) : IsFiniteMeasure (minNormal m n) :=
  ⟨lt_of_le_of_lt (minNormal_le m n univ).1 (measure_lt_top _ _)⟩

theorem minNormal_positive (m n a b : ℝ) (h : a < b) :
    0 < (minNormal m n).real (Ioc a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  rw [minNormal,withDensity_apply']
  intro he
  have ha := (lintegral_eq_zero_iff ((pdf_meas m).min (pdf_meas n))).mp he
  have hn : ∀ᵐ _ : ℝ ∂dx.restrict (Ioc a b), False := by
    filter_upwards [ha] with x hx
    have p : ∀ u, 0 < pdf u x := fun u =>
      ENNReal.mul_pos (ENNReal.inv_pos.mpr normZ_finite).ne' (bell_positive (x-u)).ne'
    exact (ne_of_gt (lt_min (p m) (p n))) hx
  have hz : dx (Ioc a b) = 0 := by
    rw [ae_iff] at hn
    simpa only [not_false_eq_true,Set.ofPred_true,Measure.restrict_apply_univ] using hn
  rw [dx_length] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))) hz

def shiftedFloor (r s b m n x d : ℝ) :=
  max 0 ((minNormal m n).real (Ioc (-r/s) ((b-r)/s)) -
    normZ.toReal⁻¹ * (|(b-r)/s-(x-r)/s|+2*|d|))

variable {Y : Type} [MeasurableSpace Y]
theorem shifted_slice (r s b m n : ℝ) (hs : 0 < s) {f d : Y → ℝ} (hf : Measurable f)
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) (y : Y) :
    shiftedFloor r s b m n (f y) (d y) ≤
      condP (fun z => m-d z) (mistake r s f A) y +
      condP (fun z => n+d z) (mistake r s (-f) A) y := by
  let E := Prod.mk y ⁻¹' mistake r s f A
  let F := Prod.mk y ⁻¹' mistake r s (-f) A
  let W := Ioc ((f y-r)/s) ((b-r)/s)
  have k := shift_cap m (m-d y) E ((mistake_ms r s hf ha).preimage measurable_prodMk_left)
  have j := shift_cap n (n+d y) F ((mistake_ms r s hf.neg ha).preimage measurable_prodMk_left)
  rw [sub_sub_cancel] at k
  rw [show n-(n+d y) = -d y by ring,abs_neg] at j
  have sub : Ioc (-r/s) ((b-r)/s) ⊆ E ∪ F ∪ W := by
    rintro z ⟨p,q⟩
    rcases le_or_gt z ((f y-r)/s) with h|h
    · exact Or.inl (dispute r s (f y) hs (fun i => (y,i) ∈ A) ⟨p,h⟩)
    · exact Or.inr ⟨h,q⟩
  have c : (normal m).real W ≤ normZ.toReal⁻¹ * |(b-r)/s-(f y-r)/s| := by
    rcases le_or_gt ((f y-r)/s) ((b-r)/s) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)];exact gaussian_cap _ _ _ h
    · unfold W; rw [Ioc_eq_empty_of_le h.le,measureReal_empty];positivity
  have p := (measureReal_mono (μ:=minNormal m n) sub).trans (measureReal_union_le _ _)
  have u := measureReal_union_le (μ:=minNormal m n) E F
  have e := ENNReal.toReal_mono (measure_ne_top _ _) (minNormal_le m n E).1
  have g := ENNReal.toReal_mono (measure_ne_top _ _) (minNormal_le m n F).2
  have a := ENNReal.toReal_mono (measure_ne_top _ _) (minNormal_le m n W).1
  refine max_le (add_nonneg measureReal_nonneg measureReal_nonneg) ?_
  change _ ≤ (normal (m-d y)).real E + (normal (n+d y)).real F
  simp only [measureReal_def] at p u k j c ⊢
  linarith only [e,g,a,k,j,c,p,u]

end
end BeyondFit
