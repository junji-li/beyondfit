import BeyondFit.MarginBound
import BeyondFit.Decision
namespace BeyondFit
open MeasureTheory Set
variable {Y I : Type} [MeasurableSpace Y] [Fintype I] (P : Measure Y) [IsProbabilityMeasure P]

def lowerEvent (R : Y → ℝ) (s a : ℝ) : Set (Y × ℝ) := {p | R p.1+s*p.2 ≤ a}

omit [IsProbabilityMeasure P] in
theorem smooth_cdf {R : Y → ℝ} (m : Measurable R) {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (P.prod std).real (lowerEvent R s a) = ∫ y, Phi ((a-R y)/s) ∂P := by
  have h : MeasurableSet (lowerEvent R s a) :=
    measurableSet_le ((m.comp measurable_fst).add (measurable_const.mul measurable_snd)) measurable_const
  rw [slice_prob _ _ h]
  apply integral_congr_ae
  filter_upwards with y
  have e : Prod.mk y ⁻¹' lowerEvent R s a = Iic ((a-R y)/s) := by
    ext z
    change R y+s*z ≤ a ↔ z ≤ _
    rw [le_div_iff₀ hs];constructor <;> intro <;> nlinarith
  rw [e];rfl

theorem symmetric_mid {T : Y → Y} (t : MeasurePreserving T P P)
    {R : Y → ℝ} (m : Measurable R) (r : ∀ y, R (T y) = -R y)
    {s : ℝ} (hs : 0 < s) : (P.prod std).real (lowerEvent R s 0) = 1/2 := by
  let f := fun y => Phi ((0-R y)/s)
  have mf : Measurable f := by have := Phi_continuous.measurable;unfold f;fun_prop
  have i := unit_integrable P mf (fun _ => Phi_unit _)
  have eq : (∫ y, f y ∂P) = ∫ y, 1-f y ∂P := by
    conv_lhs => rw [← t.map_eq,integral_map t.measurable.aemeasurable mf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with y
    unfold f
    rw [r,show (0- -R y)/s = -((0-R y)/s) by ring,Phi_symm]
  rw [integral_sub (integrable_const _) i,integral_const,probReal_univ,one_smul] at eq
  rw [smooth_cdf P m hs]
  change (∫ y, f y ∂P) = _
  linarith

theorem smooth_lower {T : Y → Y} (t : MeasurePreserving T P P)
    {R : Y → ℝ} (m : Measurable R) (r : ∀ y, R (T y) = -R y)
    {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    1/2 - normZ.toReal⁻¹*(a/s) ≤ (P.prod std).real (lowerEvent R s (-a)) := by
  have g : ∀ x, Integrable (fun y => Phi ((x-R y)/s)) P := by
    intro x
    exact unit_integrable P (by have := Phi_continuous.measurable;fun_prop) (fun _ => Phi_unit _)
  rw [← symmetric_mid P t m r hs,smooth_cdf P m hs,smooth_cdf P m hs,sub_le_comm,
    ← integral_sub (g 0) (g (-a))]
  apply le_trans (b:=∫ _ : Y, normZ.toReal⁻¹*(a/s) ∂P)
  · apply integral_mono ((g 0).sub (g (-a))) (integrable_const _)
    intro y
    have e := (abs_le.mp (Phi_lip ((0-R y)/s) ((-a-R y)/s))).2
    rw [show (0-R y)/s-(-a-R y)/s=a/s by ring,abs_of_nonneg (div_nonneg ha hs.le)] at e
    exact e
  · rw [integral_const,probReal_univ,one_smul]

theorem left_tail (V w : Y → I → ℝ) (x v : ℝ) (hv : 0 < v) (hw : ∀ y i, 0 ≤ w y i)
    (hs : ∀ y, ∑ i, w y i = 1) (law : ∀ i, MeasurePreserving (fun y => V y i/v) P std) :
    P.real {y | (∑ i, w y i*V y i) ≤ x} ≤ Fintype.card I*Phi (x/v) := by
  let A := fun i => (fun y => V y i/v) ⁻¹' Iic (x/v)
  have h : {y | (∑ i, w y i*V y i) ≤ x} ⊆ ⋃ i, A i := by
    intro y hy
    by_contra hh
    have gt : ∀ i, x < V y i := by
      intro i
      by_contra! e
      exact hh (mem_iUnion.mpr ⟨i,show V y i/v ≤ x/v by gcongr⟩)
    have pos : ∃ i, 0 < w y i := by
      by_contra! e
      have a := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => e i)
      linarith [hs y]
    obtain ⟨i,u⟩ := pos
    have g : (∑ i, w y i*x) < ∑ i, w y i*V y i :=
      Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (gt j).le (hw y j))
        ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (gt i) u⟩
    rw [← Finset.sum_mul,hs,one_mul] at g
    exact not_lt.mpr hy g
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  have e : ∀ i, P.real (A i) = Phi (x/v) := fun i =>
    (law i).measureReal_preimage measurableSet_Iic.nullMeasurableSet
  simp [e]

end BeyondFit
