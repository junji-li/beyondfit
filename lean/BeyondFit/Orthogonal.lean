import BeyondFit.Spectral
import BeyondFit.Attain
/-! A.2, A.4. Work with a supplied compact orthogonal factorization.
The lemmas derive the inverse equations, Bessel's bound, and unrestricted
ridge normal equations. No basis is estimated from the noise. -/
namespace BeyondFit
open Matrix
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K] [DecidableEq K]

theorem bessel (Q : Matrix I K ℝ) (hQ : Qᵀ * Q = 1) (y : I → ℝ) :
    ∑ i, (Qᵀ *ᵥ y) i ^ 2 ≤ ∑ i, y i ^ 2 := by
  let z := Qᵀ *ᵥ y
  have hy : 0 ≤ (y-Q *ᵥ z) ⬝ᵥ (y-Q *ᵥ z) :=
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,rotation Q hQ,
    dotProduct_comm (Q *ᵥ z) y, dotProduct_mulVec, ← mulVec_transpose] at hy
  change 0 ≤ y ⬝ᵥ y - z ⬝ᵥ z - (z ⬝ᵥ z - z ⬝ᵥ z) at hy
  simp only [sq]
  change z ⬝ᵥ z ≤ y ⬝ᵥ y
  linarith

theorem reverse_order (A : Matrix I K ℝ) (F : Matrix T K ℝ)
    (L : Matrix K I ℝ) (R : Matrix K T ℝ) (ha : L*A=1) (hf : R*F=1)
    (sa : (A*L)ᵀ = A*L) (sf : (F*R)ᵀ = F*R) :
    let M := A*Fᵀ
    let G := Rᵀ*L
    M*G*M = M ∧ G*M*G = G ∧ (M*G)ᵀ = M*G ∧ (G*M)ᵀ = G*M := by
  have h : Fᵀ*Rᵀ = 1 := by rw [← transpose_mul,hf,transpose_one]
  have p : A*Fᵀ*(Rᵀ*L) = A*L := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᵀ,h,Matrix.one_mul]
  have q : Rᵀ*L*(A*Fᵀ) = F*R := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,ha,Matrix.one_mul,← transpose_mul,sf]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [p, Matrix.mul_assoc, ← Matrix.mul_assoc L, ha,Matrix.one_mul]
  · rw [Matrix.mul_assoc, p,Matrix.mul_assoc,← Matrix.mul_assoc L,ha,Matrix.one_mul]
  · rw [p,sa]
  · rw [q,sf]

theorem orthogonal_foc (U : Matrix I K ℝ) (V : Matrix T K ℝ)
    (hU : Uᵀ*U = 1) (hV : Vᵀ*V = 1) (s x : K → ℝ)
    (r : ℝ) (hr : 0 < r) :
    let Z := fun i => root (s i) (x i) r
    let M := U * diagonal s * Vᵀ
    M *ᵥ (V *ᵥ x - Mᵀ *ᵥ (U *ᵥ Z)) = r • (U *ᵥ Z) := by
  dsimp only
  rw [transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose]
  simp only [← mulVec_mulVec]
  rw [mulVec_mulVec _ Uᵀ U,hU,one_mulVec, mulVec_sub,mulVec_mulVec _ Vᵀ V,
    mulVec_mulVec _ Vᵀ V,hV,one_mulVec,one_mulVec, ← mulVec_smul]
  congr 1
  ext i
  simp only [mulVec_diagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (ridge_foc (s i) (x i) r hr).1

omit [DecidableEq K] in
theorem ridge_excess (M : Matrix I T ℝ) (p : T → ℝ) (w z : I → ℝ) (r : ℝ)
    (hf : M *ᵥ (p-Mᵀ *ᵥ w) = r • w) :
    let e := p-Mᵀ *ᵥ w
    let d := Mᵀ *ᵥ z
    (e-d) ⬝ᵥ (e-d) + r*((w+z) ⬝ᵥ (w+z)) - (e ⬝ᵥ e + r*(w ⬝ᵥ w)) =
    d ⬝ᵥ d + r*(z ⬝ᵥ z) := by
  dsimp only
  have k : (Mᵀ *ᵥ z) ⬝ᵥ (p-Mᵀ *ᵥ w) = r*(z ⬝ᵥ w) := by
    rw [mulVec_transpose,← dotProduct_mulVec,hf,dotProduct_smul,smul_eq_mul]
  rw [sub_dotProduct,dotProduct_sub _ _ (Mᵀ *ᵥ z),dotProduct_sub (Mᵀ *ᵥ z) _ (Mᵀ *ᵥ z),add_dotProduct,dotProduct_add,dotProduct_add,
    dotProduct_comm (p-Mᵀ *ᵥ w) (Mᵀ *ᵥ z),k,dotProduct_comm w z]
  ring

theorem orthogonal_inverse (U : Matrix I K ℝ) (V : Matrix T K ℝ)
    (hU : Uᵀ*U = 1) (hV : Vᵀ*V = 1) (s : K → ℝ) (hs : ∀ i, 0 < s i) :
    let M := U*diagonal s*Vᵀ
    let G := V*diagonal (fun i => (s i)⁻¹)*Uᵀ
    M*G=U*Uᵀ ∧ G*M=V*Vᵀ ∧ M*G*M=M := by
  have d : diagonal s * diagonal (fun i => (s i)⁻¹) = (1 : Matrix K K ℝ) := by
    rw [diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hs _).ne']
  have e : diagonal (fun i => (s i)⁻¹) * diagonal s = (1 : Matrix K K ℝ) := by
    rw [diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (hs _).ne']
  dsimp only
  have p : U*diagonal s*Vᵀ*(V*diagonal (fun i => (s i)⁻¹)*Uᵀ) = U*Uᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V,hV,Matrix.one_mul,← Matrix.mul_assoc (diagonal s),d,Matrix.one_mul]
  refine ⟨p,?_,?_⟩
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul,← Matrix.mul_assoc (diagonal _),e,Matrix.one_mul]
  · rw [p]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U,hU,Matrix.one_mul]

end BeyondFit
