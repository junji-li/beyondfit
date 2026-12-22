import BeyondFit.Orthogonal
import BeyondFit.Binary
namespace BeyondFit
open MeasureTheory Matrix Set
section Coordinates
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K] [DecidableEq K]

theorem recover_axis (U : Matrix I K ℝ) (V : Matrix T K ℝ)
    (s : K → ℝ) (e : T → ℝ) (w : I → ℝ) (r : ℝ)
    (hu : Uᵀ*U = 1) (hs : ∀ k, 0 < s k)
    (h : (U * diagonal s * Vᵀ) *ᵥ e = r • w) :
    ∀ k, (Vᵀ *ᵥ e) k = r*(Uᵀ *ᵥ w) k / s k := by
  have g := congrArg (fun v => Uᵀ *ᵥ v) h
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_mulVec _ Uᵀ U,hu,one_mulVec,
    mulVec_smul] at g
  intro k
  apply labelled _ _ _ _ (hs k)
  simpa only [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun g k

theorem E2_coordinates (U : Matrix I K ℝ) (V : Matrix T K ℝ) (s : K → ℝ)
    (e v : T → ℝ) (f w : I → ℝ) (r t : ℝ)
    (hu : Uᵀ*U = 1) (hv : Vᵀ*V = 1) (hs : ∀ k, 0 < s k)
    (h : (U * diagonal s * Vᵀ) *ᵥ e = r • w)
    (g : (U * diagonal s * Vᵀ)ᵀ *ᵥ f = t • v) (S : Finset K) :
    (∑ k ∈ S, (Vᵀ *ᵥ e) k * (Uᵀ *ᵥ f) k / s k) =
      ∑ k ∈ S, (r*(Uᵀ *ᵥ w) k / s k)*(t*(Vᵀ *ᵥ v) k / s k)/s k := by
  rw [transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,← Matrix.mul_assoc] at g
  exact Finset.sum_congr rfl fun k _ => by
    rw [recover_axis U V s e w r hu hs h k,recover_axis V U s f v t hv hs g k]

end Coordinates

variable {Y : Type} [MeasurableSpace Y]

theorem rescale_mass (μ : Measure Y) {p : Y → ℝ} (hp : Measurable p) (a : ℝ) (ha : 0 < a)
    (E : Set Y) :
    (μ.withDensity (fun y => ENNReal.ofReal (p y/a))).real E =
      (μ.withDensity (fun y => ENNReal.ofReal (p y))).real E / a := by
  have e : (fun y => ENNReal.ofReal (p y/a)) = ENNReal.ofReal a⁻¹ •
      (fun y => ENNReal.ofReal (p y)) := by
    ext y;rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),div_eq_inv_mul]
  rw [e,withDensity_smul _ hp.ennreal_ofReal,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),div_eq_inv_mul];rfl

theorem selected_optimum (μ : Measure Y) {p q : Y → ℝ} (hp : Measurable p) (hq : Measurable q)
    (U V J : Set Y) (hu : MeasurableSet U) (hv : MeasurableSet V) (hj : MeasurableSet J)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    [IsProbabilityMeasure (μ.withDensity (fun y => ENNReal.ofReal (p y)))]
    [IsProbabilityMeasure (μ.withDensity (fun y => ENNReal.ofReal (q y)))] :
    let P := μ.withDensity (fun y => ENNReal.ofReal (p y))
    let Q := μ.withDensity (fun y => ENNReal.ofReal (q y))
    let cost := fun A => P.real (wrong A U ∩ J)/a + Q.real (wrong A V ∩ J)/b
    let M := μ.withDensity (fun y => ENNReal.ofReal (min (p y/a) (q y/b)))
    IsLeast {r | ∃ A, MeasurableSet A ∧ cost A = r} (M.real (wrong U V ∩ J)) := by
  intro P Q cost M
  let F := fun y => p y/a
  let G := fun y => q y/b
  have mf : Measurable F := hp.div_const _
  have mg : Measurable G := hq.div_const _
  let L := μ.withDensity (fun y => ENNReal.ofReal (F y))
  let R := μ.withDensity (fun y => ENNReal.ofReal (G y))
  have i : IsFiniteMeasure L := by
    have e : (fun y => ENNReal.ofReal (F y)) = ENNReal.ofReal a⁻¹ • (fun y => ENNReal.ofReal (p y)) := by
      ext y;unfold F;rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),div_eq_inv_mul]
    unfold L;rw [e,withDensity_smul _ hp.ennreal_ofReal]
    constructor;rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one];exact ENNReal.ofReal_lt_top
  have j : IsFiniteMeasure R := by
    have e : (fun y => ENNReal.ofReal (G y)) = ENNReal.ofReal b⁻¹ • (fun y => ENNReal.ofReal (q y)) := by
      ext y;unfold G;rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),div_eq_inv_mul]
    unfold R;rw [e,withDensity_smul _ hq.ennreal_ofReal]
    constructor;rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one];exact ENNReal.ofReal_lt_top
  have u : L ⊓ R = M := minimum_measure _ mf mg
  have m : IsFiniteMeasure M := ⟨lt_of_le_of_lt
    (Measure.le_iff'.mp (show M ≤ L by rw [← u];exact inf_le_left) _) (measure_lt_top L _)⟩
  have e : ∀ A, cost A = L.real (wrong A U ∩ J) + R.real (wrong A V ∩ J) := by
    intro A;exact congrArg₂ (·+·) (rescale_mass μ hp a ha _).symm (rescale_mass μ hq b hb _).symm
  constructor
  · let H := {y | F y ≤ G y}
    have hh : MeasurableSet H := measurableSet_le mf mg
    let A := (V ∩ H) ∪ (U ∩ Hᶜ)
    refine ⟨A,(hv.inter hh).union (hu.inter hh.compl),?_⟩
    have t : wrong A U ∩ J = (wrong U V ∩ J) ∩ H := by
      ext y;simp only [wrong,A,Set.mem_sdiff,mem_inter_iff,mem_union,mem_compl_iff];tauto
    have v : wrong A V ∩ J = (wrong U V ∩ J) ∩ Hᶜ := by
      ext y;simp only [wrong,A,Set.mem_sdiff,mem_inter_iff,mem_union,mem_compl_iff];tauto
    have z : (L ⊓ R) (wrong U V ∩ J) = L ((wrong U V ∩ J) ∩ H) + R ((wrong U V ∩ J) ∩ Hᶜ) :=
      cut_density _ mf mg _ (((hu.diff hv).union (hv.diff hu)).inter hj)
    rw [e,t,v,← u,measureReal_def,measureReal_def,measureReal_def,z,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · rintro _ ⟨A,_,rfl⟩
    rw [e]
    have s : wrong U V ∩ J ⊆ (wrong A U ∩ J) ∪ (wrong A V ∩ J) := by
      intro y;simp only [wrong,mem_union,mem_inter_iff,Set.mem_sdiff];tauto
    apply (measureReal_mono s).trans
    apply (measureReal_union_le _ _).trans
    rw [← u]
    exact add_le_add (ENNReal.toReal_mono (measure_ne_top L _) (Measure.le_iff'.mp inf_le_left _))
      (ENNReal.toReal_mono (measure_ne_top R _) (Measure.le_iff'.mp inf_le_right _))

end BeyondFit
