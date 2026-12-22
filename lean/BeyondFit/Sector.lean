import BeyondFit.Plane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
namespace BeyondFit
open MeasureTheory Set Real Filter Topology

noncomputable def scoreAt (t : ℝ) (p : ℝ × ℝ) := cos t*p.1 + sin t*p.2
def wedge (t : ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ scoreAt t p ≤ 0}
noncomputable def angleMass (t : ℝ) := gauss₂.real (wedge t)

theorem wedge_ms (t : ℝ) : MeasurableSet (wedge t) := by
  have h : Measurable (scoreAt t) := by unfold scoreAt;fun_prop
  exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le h measurable_const)

theorem angle_zero : angleMass 0 = 0 := by
  have e : wedge 0 = ∅ := by ext p;simp [wedge,scoreAt]
  rw [angleMass,e,measureReal_empty]

theorem angle_quarter : angleMass (π/2) = 1/4 := by
  have e : wedge (π/2) = Ioi 0 ×ˢ Iic 0 := by ext p;simp [wedge,scoreAt]
  rw [angleMass,e,measureReal_prod_prod,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]
  change (1-Phi 0)*Phi 0=_
  rw [Phi_zero];norm_num

theorem angle_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a+b ≤ π/2) :
    angleMass (a+b) = angleMass a + angleMass b := by
  rcases ha.eq_or_lt with e|u
  · rw [← e,angle_zero,zero_add,zero_add]
  rcases hb.eq_or_lt with e|v
  · rw [← e,angle_zero,add_zero,add_zero]
  have h := Real.pi_pos
  have s := Real.sin_pos_of_pos_of_lt_pi u (by linarith)
  have t := Real.sin_pos_of_pos_of_lt_pi v (by linarith)
  have k := Real.sin_pos_of_pos_of_lt_pi (add_pos u v) (by linarith)
  have m := turn_normal (cos a) (-sin a) (by rw [neg_sq,cos_sq_add_sin_sq])
    (by have q := cos_nonneg_of_mem_Icc (x:=a) ⟨by linarith,by linarith⟩;linarith)
  let B := turn (cos a) (-sin a) ⁻¹' wedge b
  have eq : B = {p | 0 < scoreAt a p ∧ scoreAt (a+b) p ≤ 0} := by
    ext p
    simp only [B,mem_preimage,wedge,mem_ofPred_eq,scoreAt,turn,cos_add,sin_add]
    constructor <;> rintro ⟨x,y⟩ <;> constructor <;> linarith
  have ds : Disjoint (wedge a) B := by
    rw [eq]
    exact disjoint_left.mpr fun _ x y => not_lt.mpr x.2 y.1
  have un : wedge (a+b) = wedge a ∪ B := by
    rw [eq]
    ext p
    have id : sin (a+b)*scoreAt a p = sin b*p.1 + sin a*scoreAt (a+b) p := by
      unfold scoreAt;rw [sin_add,cos_add];linear_combination sin b*p.1*(cos_sq_add_sin_sq a)
    simp only [wedge,mem_ofPred_eq,mem_union]
    constructor
    · rintro ⟨x,y⟩
      rcases le_or_gt (scoreAt a p) 0 with g|g
      · exact Or.inl ⟨x,g⟩
      · exact Or.inr ⟨g,y⟩
    · rintro (⟨x,y⟩|⟨x,y⟩)
      · refine ⟨x,?_⟩
        apply nonpos_of_mul_nonpos_right _ s
        linarith [mul_pos t x,mul_nonpos_of_nonneg_of_nonpos k.le y]
      · refine ⟨?_,y⟩
        apply pos_of_mul_pos_right _ t.le
        linarith [mul_pos k x,mul_nonpos_of_nonneg_of_nonpos s.le y]
  rw [angleMass,un,measureReal_union ds ((wedge_ms b).preimage m.measurable)]
  exact congrArg (_ + ·) (m.measureReal_preimage (wedge_ms b).nullMeasurableSet)

end BeyondFit
