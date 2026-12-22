import BeyondFit.Baseline
namespace BeyondFit
open MeasureTheory Set
variable {Y I : Type} [MeasurableSpace Y] [Fintype I] (P : Measure Y) [IsProbabilityMeasure P]

theorem T3_zero {T : Y → Y} (t : MeasurePreserving T P P)
    {R : Y → ℝ} (m : Measurable R) (r : ∀ y, R (T y) = -R y)
    {s a Δ v : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hv : 0 < v)
    (V w : Y × ℝ → I → ℝ) (hw : ∀ y i, 0 ≤ w y i) (hz : ∀ y, ∑ i, w y i = 1)
    (law : ∀ i, MeasurePreserving (fun y => V y i/v) (P.prod std) std)
    (eq : ∀ y, R y.1+s*y.2 = ∑ i, w y i*V y i)
    {b : Y → ℝ} (mb : Measurable b) (h : ∀ y, Δ-a ≤ b y)
    (Q : Measure (Y × ℝ)) :
    let ν := (P.prod std) ⊓ Q
    let C := {p : Y × ℝ | 0 < Δ+(R p.1+s*p.2) ∧ Δ+(R p.1+s*p.2) ≤ b p.1}
    max 0 (1/2-Fintype.card I*Phi (-Δ/v)-normZ.toReal⁻¹*(a/s)-(1-ν.real univ)) ≤ ν.real C := by
  intro ν C
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (Measure.le_iff'.mp inf_le_left univ)
    (measure_lt_top (P.prod std) univ)⟩
  have jt : Measurable (fun p : Y × ℝ => Δ+(R p.1+s*p.2)) := by fun_prop
  have mc : MeasurableSet C := (measurableSet_lt measurable_const jt).inter
    (measurableSet_le jt (mb.comp measurable_fst))
  apply zero_effect_lower (P.prod std) ν C (lowerEvent R s (-Δ)) (lowerEvent R s (-a))
    _ _ (smooth_lower P t m r hs ha) _ _ mc
    (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.mp inf_le_left _))
  · apply le_trans _ (left_tail (P.prod std) V w (-Δ) v hv hw hz law)
    exact measureReal_mono (fun p hp => by
      change (∑ i, w p i*V p i) ≤ -Δ;rw [← eq];exact hp)
  · intro p hp
    by_cases g : R p.1+s*p.2 ≤ -Δ
    · exact Or.inr g
    · exact Or.inl (zero_effect_event _ _ _ _ _ rfl (h p.1) ⟨lt_of_not_ge g,hp⟩)

theorem T3_coincident {T : Y → Y} (t : MeasurePreserving T P P)
    {R : Y → ℝ} (m : Measurable R) (r : ∀ y, R (T y) = -R y)
    {s Δ : ℝ} (hs : 0 < s) (hd : 0 ≤ Δ) :
    (P.prod std).real {p : Y × ℝ | 0 < Δ+(R p.1+s*p.2) ∧ Δ+(R p.1+s*p.2) ≤ Δ} =
    1/2 - (P.prod std).real (lowerEvent R s (-Δ)) := by
  have k : MeasurableSet (lowerEvent R s (-Δ)) :=
    measurableSet_le ((m.comp measurable_fst).add (measurable_const.mul measurable_snd)) measurable_const
  have e : {p : Y × ℝ | 0 < Δ+(R p.1+s*p.2) ∧ Δ+(R p.1+s*p.2) ≤ Δ} =
      lowerEvent R s 0 \ lowerEvent R s (-Δ) := by
    ext p
    simp only [lowerEvent,mem_ofPred_eq,Set.mem_sdiff,not_le]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have sub : lowerEvent R s (-Δ) ⊆ lowerEvent R s 0 := fun _ g => le_trans g (neg_nonpos.mpr hd)
  rw [e,measureReal_sdiff sub k,symmetric_mid P t m r hs]

end BeyondFit
