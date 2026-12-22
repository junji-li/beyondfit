import BeyondFit.PanelLaw
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y I : Type} [MeasurableSpace Y] [Fintype I]

theorem margin_tail (μ : Measure Y) [IsProbabilityMeasure μ]
    (V w : Y → I → ℝ) (r v : ℝ) (hv : 0 < v)
    (hw : ∀ y i, 0 ≤ w y i) (hs : ∀ y, ∑ i, w y i = 1)
    (law : ∀ i, MeasurePreserving (fun y => V y i/v) μ std) :
    μ.real {y | r ≤ |∑ i, w y i*V y i|} ≤ 2*Fintype.card I*Phi (-r/v) := by
  let B := Iic (-(r/v)) ∪ Ici (r/v)
  let A := fun i => (fun y => V y i/v) ⁻¹' B
  have h : {y | r ≤ |∑ i, w y i*V y i|} ⊆ ⋃ i, A i := by
    intro y hy
    by_contra hh
    have e : ∀ i, |V y i| < r := by
      intro i
      by_contra! a
      apply hh
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      have k : r/v ≤ |V y i/v| := by rw [abs_div,abs_of_pos hv];gcongr
      exact (le_abs.mp k).elim Or.inr (fun z => Or.inl (by change V y i/v ≤ -(r/v);linarith))
    have ni : Nonempty I := by
      by_contra! hi;have g := hs y;simp at g
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |V y i|)
      Finset.univ_nonempty
    exact not_lt.mpr hy ((simplex_absolute _ _ _ (hw y) (hs y)
      (fun j => hi j (Finset.mem_univ j))).trans_lt (e i))
  have e := measureReal_union_le (μ:=normal 0) (Iic (-(r/v))) (Ici (r/v))
  rw [lower_mass,upper_mass,sub_zero,zero_sub,← two_mul] at e
  refine (measureReal_mono h).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  have a : ∀ i, μ.real (A i) ≤ 2*Phi (-(r/v)) := fun i =>
    ((law i).measureReal_preimage (measurableSet_Iic.union measurableSet_Ici).nullMeasurableSet).trans_le e
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,neg_div];exact le_of_eq (by ring)

theorem T3_margin (μ : Measure Y) [IsProbabilityMeasure μ] (κ d τ v : ℝ) (hk : 0 ≤ κ)
    (hv : 0 < v) (V w : (Y × ℝ) × ℝ → I → ℝ)
    (hw : ∀ y i, 0 ≤ w y i) (hs : ∀ y, ∑ i, w y i = 1)
    (law : ∀ i, MeasurePreserving (fun y => V y i/v) (world μ 0) std)
    (b c t : (Y × ℝ) × ℝ → ℝ) (gap : ∀ y, d ≤ c y-b y)
    (cent : ∀ y, t y - (b y+c y)/2 = τ + ∑ i, w y i*V y i) :
    let m := d/2-|τ|
    max 0 (2*Phi (-κ/2) - Real.exp (-(κ^2)/8)*(2*Fintype.card I*Phi (-m/v))) ≤
      (world μ (-(κ/2)) ⊓ world μ (κ/2)).real {y | b y < t y ∧ t y ≤ c y} := by
  intro m
  let C := {y | b y < t y ∧ t y ≤ c y}
  let E := {y | m ≤ |∑ i, w y i*V y i|}
  let ν := world μ (-(κ/2)) ⊓ world μ (κ/2)
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (Measure.le_iff'.mp inf_le_left univ)
    (measure_lt_top (world μ (-(κ/2))) univ)⟩
  have s : univ ⊆ C ∪ E := by
    intro y _
    by_cases h : y ∈ E
    · exact Or.inr h
    · exact Or.inl (forced_disagreement _ _ _ _ _ _ (cent y) (gap y) (lt_of_not_ge h))
  have u := (measureReal_mono (μ:=ν) s).trans (measureReal_union_le C E)
  have eq : ν.real univ = 2*Phi (-κ/2) := full_overlap μ κ hk
  rw [eq] at u
  have e : ν E ≤ ENNReal.ofReal (Real.exp (-(κ^2)/8)) * world μ 0 E := by
    unfold ν
    rw [midpoint_measure _ _ hk,withDensity_apply',← setLIntegral_const]
    exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (bounded_weight _ _ hk).1.2
  have r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at r
  have g : ν.real E ≤ Real.exp (-(κ^2)/8)*(2*Fintype.card I*Phi (-m/v)) :=
    r.trans (mul_le_mul_of_nonneg_left (margin_tail (world μ 0) V w m v hv hw hs law)
      (Real.exp_pos _).le)
  change max _ _ ≤ ν.real C
  exact max_le measureReal_nonneg (by linarith)

end BeyondFit
