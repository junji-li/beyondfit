import BeyondFit.Directions
import BeyondFit.Orthogonal
namespace BeyondFit
open Matrix
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K] [DecidableEq K]

omit [Fintype I] [Fintype T] in
theorem factor_realization (U : Matrix I K ℝ) (V : Matrix T K ℝ) (a c s : K → ℝ)
    (hs : ∀ i, 0 < s i) :
    let z := fun i => Real.sqrt (s i)
    let A := U * diagonal z
    let F := V * diagonal z
    let d := fun i => a i/z i
    let b := fun i => c i/z i
    A*Fᵀ = U * diagonal s * Vᵀ ∧ F *ᵥ d = V *ᵥ a ∧ A *ᵥ b = U *ᵥ c ∧
    d ⬝ᵥ b = ∑ i, a i*c i/s i := by
  intro z A F d b
  have h : ∀ i, 0 < z i := fun i => Real.sqrt_pos.mpr (hs i)
  have e : diagonal z * diagonal z = diagonal s := by
    rw [diagonal_mul_diagonal]
    congr 1;ext i;exact Real.mul_self_sqrt (hs i).le
  have g : ∀ x : K → ℝ, diagonal z *ᵥ (fun i => x i/z i) = x := by
    intro x;ext i;rw [mulVec_diagonal];exact mul_div_cancel₀ _ (h i).ne'
  refine ⟨?_,?_,?_,?_⟩
  · unfold A F;rw [transpose_mul,diagonal_transpose,← Matrix.mul_assoc,Matrix.mul_assoc U,e]
  · unfold F d;rw [← mulVec_mulVec,g]
  · unfold A b;rw [← mulVec_mulVec,g]
  · apply Finset.sum_congr rfl
    intro i _
    unfold d b z;rw [div_mul_div_comm,Real.mul_self_sqrt (hs i).le]

omit [DecidableEq K] in
theorem centered_correction (U : Matrix I K ℝ) (z : K → ℝ)
    (h : ∀ k, ∑ i, U i k = 0) : ∑ i, (U *ᵥ z) i = 0 := by
  simp only [mulVec,dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,h,zero_mul,Finset.sum_const_zero]

theorem ridge_simplex (U : Matrix I K ℝ) (V : Matrix T K ℝ) (s a : K → ℝ) (r u : ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (hr : 0 < r)
    (hc : ∀ k, ∑ i, U i k = 0) (hp : 0 < u) (hn : ∑ _ : I, u = 1)
    (hs : ∑ k, (root (s k) (a k) r)^2 < u^2) :
    let z := fun k => root (s k) (a k) r
    let w := U *ᵥ z
    let M := U * diagonal s * Vᵀ
    let p := V *ᵥ a
    let f := fun y => (p-Mᵀ *ᵥ y) ⬝ᵥ (p-Mᵀ *ᵥ y) + r*(y ⬝ᵥ y)
    (∑ i, (u+w i)) = 1 ∧ (∀ i, 0 < u+w i) ∧
    ∀ y, y ≠ w → f w < f y := by
  intro z w M p f
  have c : ∑ i, w i = 0 := centered_correction U z hc
  have e : ∑ i, w i^2 = ∑ k, z k^2 := by
    simp only [sq]
    exact rotation U hu z z
  refine ⟨by rw [Finset.sum_add_distrib,hn,c,add_zero],fun i =>
    interior w i u hp (e.trans_lt hs),?_⟩
  intro y hy
  let v := y-w
  have j : w+v=y := add_sub_cancel _ _
  have b : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have t : v i ≠ 0 := sub_ne_zero.mpr hi
    exact lt_of_lt_of_le (mul_self_pos.mpr t) (Finset.single_le_sum
      (f:=fun j => v j*v j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
  have d : 0 ≤ (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have k : M *ᵥ (p - Mᵀ *ᵥ w) = r • w := orthogonal_foc U V hu hv s a r hr
  have g := ridge_excess M p w v r k
  dsimp only at g
  rw [sub_sub,← mulVec_add,j] at g
  exact sub_pos.mp (g.trans_gt (add_pos_of_nonneg_of_pos d (mul_pos hr b)))

end BeyondFit
