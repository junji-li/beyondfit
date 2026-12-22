import BeyondFit.Variation
import BeyondFit.Finite

namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y]

/-- A decision is a measurable set in (common information, standardized report).
The first coordinate may include an independent random seed. -/
def mistake (r s : ℝ) (f : Y → ℝ) (A : Set (Y × ℝ)) : Set (Y × ℝ) :=
  {p | 0 < r+s*p.2 ∧ ¬ (p ∈ A ↔ f p.1 < r+s*p.2)}

def callAbove (r s : ℝ) (v : Y → ℝ) : Set (Y × ℝ) := {p | v p.1 < r+s*p.2}

theorem call_ms (r s : ℝ) {v : Y → ℝ} (hv : Measurable v) :
    MeasurableSet (callAbove r s v) :=
  measurableSet_lt (hv.comp measurable_fst) (measurable_const.add (measurable_const.mul measurable_snd))

theorem mistake_ms (r s : ℝ) {f : Y → ℝ} (hf : Measurable f)
    {A : Set (Y × ℝ)} (ha : MeasurableSet A) : MeasurableSet (mistake r s f A) := by
  have h := call_ms r s hf
  have e : mistake r s f A = callAbove r s (fun _ => 0) ∩
      ((A \ callAbove r s f) ∪ (callAbove r s f \ A)) := by
    ext x; simp only [mistake,callAbove,mem_ofPred_eq,mem_inter_iff,mem_union,Set.mem_sdiff];tauto
  rw [e]
  exact (call_ms _ _ measurable_const).inter ((ha.diff h).union (h.diff ha))

noncomputable def chance (μ : Measure Y) (m : Y → ℝ) (A : Set (Y × ℝ)) :=
  (μ.prod (normal 0)).real ((fun x : Y × ℝ => (x.1,x.2+m x.1)) ⁻¹' A)

noncomputable def condP (m : Y → ℝ) (A : Set (Y × ℝ)) (y : Y) :=
  (normal (m y)).real (Prod.mk y ⁻¹' A)

theorem chance_equation (μ : Measure Y) [IsProbabilityMeasure μ] {m : Y → ℝ}
    (hm : Measurable m) {A : Set (Y × ℝ)} (ha : MeasurableSet A) :
    chance μ m A = ∫ y, condP m A y ∂μ ∧ Integrable (condP m A) μ := by
  have e := ha.preimage (measurable_fst.prodMk (measurable_snd.add (hm.comp measurable_fst)))
  have g : condP m A = fun y => (normal 0).real
      (Prod.mk y ⁻¹' ((fun x : Y × ℝ => (x.1,x.2+m x.1)) ⁻¹' A)) := by
    ext y
    rw [condP,measureReal_def,← (shift_normal (m y)).map_eq,
      Measure.map_apply (shift_normal (m y)).measurable (ha.preimage measurable_prodMk_left)]
    rfl
  rw [g]
  exact ⟨slice_prob _ _ e,slice_int _ _ e⟩

noncomputable def floorRisk (r s f d : ℝ) :=
  max 0 (Phi ((f-r)/s+d) - Phi (-r/s+d) - (1-2*Phi (-|d|)))

theorem Phi_unit (x : ℝ) : Phi x ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem floor_unit (r s f d : ℝ) : floorRisk r s f d ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  have e := Phi_mono (show -|d| ≤ 0 by simp)
  rw [Phi_zero] at e
  linarith [(Phi_unit ((f-r)/s+d)).2,(Phi_unit (-r/s+d)).1]

theorem dispute (r s f : ℝ) (hs : 0 < s) (P : ℝ → Prop) :
    Ioc (-r/s) ((f-r)/s) ⊆
      {z | 0 < r+s*z ∧ ¬ (P z ↔ f < r+s*z)} ∪
      {z | 0 < r+s*z ∧ ¬ (P z ↔ -f < r+s*z)} := by
  rintro z ⟨u,v⟩
  have a := (div_lt_iff₀ hs).mp u
  have b := (le_div_iff₀ hs).mp v
  by_cases h : P z
  · exact Or.inl ⟨by nlinarith,fun i => by nlinarith [i.mp h]⟩
  · exact Or.inr ⟨by nlinarith,fun i => h (i.mpr (by nlinarith))⟩

theorem conditional_floor (r s : ℝ) (hs : 0 < s) {f d : Y → ℝ}
    (hf : Measurable f) {A : Set (Y × ℝ)} (ha : MeasurableSet A) (y : Y) :
    floorRisk r s (f y) (d y) ≤ condP (-d) (mistake r s f A) y +
      condP d (mistake r s (-f) A) y := by
  let E := Prod.mk y ⁻¹' mistake r s f A
  let F := Prod.mk y ⁻¹' mistake r s (-f) A
  have v := variation (-(d y)) (d y) F
    ((mistake_ms r s hf.neg ha).preimage measurable_prodMk_left)
  rw [show -d y-d y = -(2*d y) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      show -(2*|d y|)/2 = -|d y| by ring] at v
  have g : (normal (-d y)).real (Ioc (-r/s) ((f y-r)/s)) ≤
      (normal (-d y)).real E + (normal (-d y)).real F :=
    (measureReal_mono (dispute r s (f y) hs (fun z => (y,z) ∈ A))).trans (measureReal_union_le E F)
  have h : Phi ((f y-r)/s+d y)-Phi (-r/s+d y) ≤
      (normal (-d y)).real (Ioc (-r/s) ((f y-r)/s)) := by
    rcases le_total (-r/s) ((f y-r)/s) with e|e
    · rw [normal_interval _ _ _ e,sub_neg_eq_add,sub_neg_eq_add]
    · exact (sub_nonpos.mpr (Phi_mono (add_le_add_left e _))).trans measureReal_nonneg
  refine max_le (add_nonneg measureReal_nonneg measureReal_nonneg) ?_
  change _ ≤ (normal (-d y)).real E + (normal (d y)).real F
  linarith

end BeyondFit
