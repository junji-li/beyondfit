import BeyondFit.Base
/-! A.1–2. Operators may be rectangular. The expansion uses an arbitrary
retained inverse G. For a spectral block MG and GM are the projectors. -/
namespace BeyondFit
open Matrix
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K]

theorem structural_factor (A : Matrix I K ℝ) (F : Matrix T K ℝ)
    (d c : K → ℝ) (w : I → ℝ) (v : T → ℝ) :
    (d - Aᵀ *ᵥ w) ⬝ᵥ (c - Fᵀ *ᵥ v) =
    d ⬝ᵥ c - (w ⬝ᵥ (A *ᵥ c) + (F *ᵥ d) ⬝ᵥ v - w ⬝ᵥ ((A * Fᵀ) *ᵥ v)) := by
  rw [← mulVec_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec w, dotProduct_mulVec w, dotProduct_mulVec d,
    vecMul_transpose, mulVec_transpose A]
  ring

theorem block_identity (M : Matrix I T ℝ) (G : Matrix T I ℝ)
    (p : T → ℝ) (q w : I → ℝ) (v : T → ℝ) :
    (p - Mᵀ *ᵥ w) ⬝ᵥ (G *ᵥ (q - M *ᵥ v)) =
    p ⬝ᵥ (G *ᵥ q) - (w ⬝ᵥ ((M * G) *ᵥ q) +
      p ⬝ᵥ ((G * M) *ᵥ v) - w ⬝ᵥ ((M * G * M) *ᵥ v)) := by
  simp only [← mulVec_mulVec, mulVec_sub, mulVec_transpose, sub_dotProduct,
    dotProduct_sub, dotProduct_mulVec w]
  ring

theorem full_decomposition (M : Matrix I T ℝ) (G : Matrix T I ℝ)
    (hG : M * G * M = M) (p : T → ℝ) (q w : I → ℝ) (v : T → ℝ) (h : ℝ) :
    h - (w ⬝ᵥ q + p ⬝ᵥ v - w ⬝ᵥ (M *ᵥ v)) =
      (p - Mᵀ *ᵥ w) ⬝ᵥ (G *ᵥ (q - M *ᵥ v)) +
      (- (w ⬝ᵥ (q - (M * G) *ᵥ q)) - p ⬝ᵥ (v - (G * M) *ᵥ v)) +
      (h - p ⬝ᵥ (G *ᵥ q)) := by
  rw [block_identity, hG, dotProduct_sub, dotProduct_sub]
  ring

theorem truncation (hK gK g : ℝ) : hK-g = (hK-gK)+(gK-g) := by ring

/-- The reverse-order product uses left inverses for both full-column factors. -/
theorem completion [DecidableEq K] (A : Matrix I K ℝ) (F : Matrix T K ℝ)
    (L : Matrix K I ℝ) (R : Matrix K T ℝ)
    (ha : L*A = 1) (hf : R*F = 1) (d c : K → ℝ) :
    (F *ᵥ d) ⬝ᵥ ((Rᵀ * L) *ᵥ (A *ᵥ c)) = d ⬝ᵥ c := by
  rw [← mulVec_mulVec, mulVec_mulVec c, ha, one_mulVec, dotProduct_mulVec,
    vecMul_transpose, mulVec_mulVec, hf, one_mulVec]

theorem rotation [DecidableEq K] (Q : Matrix I K ℝ)
    (hQ : Qᵀ * Q = 1) (x z : K → ℝ) :
    (Q *ᵥ x) ⬝ᵥ (Q *ᵥ z) = x ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

theorem normalized_pair (s : K → ℝ) (a b : K → ℝ) (hs : ∀ i, 0 < s i) :
    (∑ i, (a i / √(s i)) * (b i / √(s i))) = ∑ i, a i * b i / s i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [div_mul_div_comm, Real.mul_self_sqrt (hs i).le]

theorem paired_inverse [DecidableEq K] (V : Matrix T K ℝ) (U : Matrix I K ℝ)
    (s : K → ℝ) (a : T → ℝ) (b : I → ℝ) :
    a ⬝ᵥ ((V * diagonal (fun i => (s i)⁻¹) * Uᵀ) *ᵥ b) =
    ∑ i, (Vᵀ *ᵥ a) i * (Uᵀ *ᵥ b) i / s i := by
  classical
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose V]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem protection (x z : K → ℝ) (u v σ : ℝ) (hσ : 0 < σ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : σ * (∑ i, x i ^ 2) ≤ u^2) (hz : σ * (∑ i, z i ^ 2) ≤ v^2) :
    |x ⬝ᵥ z| ≤ √(∑ i, x i^2) * √(∑ i, z i^2) ∧
      √(∑ i, x i^2) * √(∑ i, z i^2) ≤ u*v/σ := by
  have ax : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have az : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [← Real.sqrt_mul ax, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  · rw [le_div_iff₀ hσ]
    have hb := Real.sqrt_le_sqrt (mul_le_mul hx hz (mul_nonneg hσ.le az) (sq_nonneg u))
    rw [Real.sqrt_mul (mul_nonneg hσ.le ax), Real.sqrt_mul hσ.le,
      Real.sqrt_mul hσ.le, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu, Real.sqrt_sq hv] at hb
    calc
      _ = (√σ * √(∑ i, x i^2)) * (√σ * √(∑ i, z i^2)) := by
        nth_rw 1 [← Real.sq_sqrt hσ.le]
        ring
      _ ≤ _ := hb

theorem inverse_scale (s a : K → ℝ) (σ u : ℝ) (hs : 0 < σ)
    (h : ∀ i, σ ≤ s i) (hu : (∑ i, a i^2) ≤ u^2) :
    σ * (∑ i, (a i / √(s i))^2) ≤ u^2 := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro i _
  have hi := hs.trans_le (h i)
  rw [div_pow, Real.sq_sqrt hi.le, ← mul_div_assoc, div_le_iff₀ hi, mul_comm σ]
  exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)

end BeyondFit
