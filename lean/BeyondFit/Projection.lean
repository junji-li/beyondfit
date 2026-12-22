import BeyondFit.Faces
import BeyondFit.Realize
namespace BeyondFit
open Matrix

noncomputable def cubeMSE (a b c : ℝ) :=
  (∑ i : Row, (a*sx i+b*sy i+c*sz i)^2)/8

theorem cube_energy (a b c : ℝ) : cubeMSE a b c = a^2+b^2+c^2 := by
  norm_num [cubeMSE,Fintype.sum_prod_type,Fin.sum_univ_two,sx,sy,sz,signBit]
  ring

theorem signal_loss (g h r x y z : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) (w : Row → ℝ) :
    cubeMSE (x-exposure w sx) (Real.sqrt g*(y-exposure w sy))
      (Real.sqrt h*(z-exposure w sz)) + r*(∑ i, w i^2) = oracleLoss g h r x y z w := by
  rw [cube_energy,mul_pow (Real.sqrt g),mul_pow (Real.sqrt h),Real.sq_sqrt hg,Real.sq_sqrt hh]
  rfl

theorem oracle_coordinate (g x y : ℝ) (hg : 0 < g) :
    (x-moment g 0.25 x)*(y-Real.sqrt g*moment g 0.1 (y/Real.sqrt g)) = x*y*oracle g := by
  have t := Real.sqrt_pos.mpr hg
  have a : 8*g+0.25 ≠ 0 := by positivity
  have b : 8*g+0.1 ≠ 0 := by positivity
  unfold moment oracle
  rw [show (1:ℝ)/4=0.25 by norm_num,show (1:ℝ)/10=0.1 by norm_num]
  field_simp
  ring

theorem cube_simplex_solution (g h r x y z : ℝ) (hg : 0 < g) (hh : 0 < h) (hr : 0 < r)
    (e : |moment 1 r x| + |moment g r y| + |moment h r z| ≤ 1) :
    let u := cubeWeights (moment 1 r x) (moment g r y) (moment h r z)
    (∑ i, u i) = 1 ∧ (∀ i, 0 ≤ u i) ∧
    ∀ w, (∑ i, w i) = 1 → oracleLoss g h r x y z u ≤ oracleLoss g h r x y z w := by
  intro u
  exact ⟨(cube_moments _ _ _).1,cube_nonnegative _ _ _ e,fun w hw =>
    oracle_optimal g h r x y z hg hh hr w hw⟩

theorem centered_ridge_loss {I T : Type} [Fintype I] [Fintype T] (M : Matrix I T ℝ)
    (h : ∀ t, ∑ i, M i t = 0) (p : T → ℝ) (u r : ℝ) (z : I → ℝ)
    (hz : ∑ i, z i = 0) :
    let w := fun i => u+z i
    let loss := fun x => (p-Mᵀ *ᵥ x) ⬝ᵥ (p-Mᵀ *ᵥ x)+r*(x ⬝ᵥ x)
    loss w = loss z + r*∑ _ : I, u^2 := by
  intro w loss
  have g : Mᵀ *ᵥ w = Mᵀ *ᵥ z := by
    ext t
    simp only [w,mulVec,dotProduct,transpose_apply,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,h,zero_mul,zero_add]
  have e : w ⬝ᵥ w = z ⬝ᵥ z + ∑ _ : I, u^2 := by
    simp only [dotProduct,w,add_mul,mul_add,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.sum_mul,hz,sq]
    ring
  unfold loss
  rw [g,e];ring

end BeyondFit
