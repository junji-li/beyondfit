import BeyondFit.Projection
namespace BeyondFit
open Matrix
noncomputable section
variable {I T K : Type} [Fintype I] [Fintype T] [Fintype K] [DecidableEq K]

def strictRidge (M : Matrix I T ℝ) (p : T → ℝ) (r : ℝ) (w : I → ℝ) : Prop :=
  let f := fun y => (p-Mᵀ *ᵥ y) ⬝ᵥ (p-Mᵀ *ᵥ y) + r*(y ⬝ᵥ y)
  (∑ i, w i) = 1 ∧ (∀ i, 0 < w i) ∧
    ∀ y, (∑ i, y i) = 1 → y ≠ w → f w < f y

def learned (U : Matrix I K ℝ) (s a : K → ℝ) (r u : ℝ) :=
  fun i => u+(U *ᵥ (fun k => root (s k) (a k) r)) i

def resid (s a : K → ℝ) (r : ℝ) :=
  fun k => a k-s k*root (s k) (a k) r

theorem side_learning (U : Matrix I K ℝ) (V : Matrix T K ℝ) (s a : K → ℝ) (r u : ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (hr : 0 < r)
    (hc : ∀ k, ∑ i, U i k = 0) (hp : 0 < u) (hn : ∑ _ : I, u = 1)
    (hs : ∑ k, (root (s k) (a k) r)^2 < u^2) :
    let z := fun k => root (s k) (a k) r
    let w := learned U s a r u
    let M := U * diagonal s * Vᵀ
    let p := V *ᵥ a
    strictRidge M p r w ∧ Uᵀ *ᵥ w = z ∧
    w ⬝ᵥ w = u+∑ k, z k^2 ∧
    p-Mᵀ *ᵥ w = V *ᵥ resid s a r ∧
    (p-Mᵀ *ᵥ w) ⬝ᵥ (p-Mᵀ *ᵥ w) = ∑ k, (resid s a r k)^2 := by
  intro z w M p
  let d := U *ᵥ z
  have hd : ∑ i, d i = 0 := centered_correction U z hc
  have hM : ∀ t, ∑ i, M i t = 0 := by
    intro t
    unfold M
    rw [Matrix.mul_assoc]
    exact centered_correction U (fun k => (diagonal s * Vᵀ) k t) hc
  have g : Uᵀ *ᵥ w = z := by
    have e : Uᵀ *ᵥ (fun _ => u) = 0 := by
      ext k;simp only [mulVec,dotProduct,transpose_apply,← Finset.sum_mul,hc,zero_mul,Pi.zero_apply]
    change Uᵀ *ᵥ ((fun _ => u)+U *ᵥ z) = z
    rw [mulVec_add,e,zero_add,mulVec_mulVec,hu,one_mulVec]
  have b : p-Mᵀ *ᵥ w = V *ᵥ resid s a r := by
    unfold M p
    rw [transpose_mul,transpose_transpose,transpose_mul,diagonal_transpose,
      ← mulVec_mulVec,← mulVec_mulVec,g,← mulVec_sub]
    congr 1;ext k;rw [Pi.sub_apply,mulVec_diagonal];rfl
  obtain ⟨e,f,j⟩ := ridge_simplex U V s a r u hu hv hr hc hp hn hs
  refine ⟨⟨e,f,?_⟩,g,?_,b,?_⟩
  · intro y hy hne
    let l := fun i => y i-u
    have hl : ∑ i, l i = 0 := by unfold l;rw [Finset.sum_sub_distrib,hy,hn,sub_self]
    have eq : (fun i => u+l i) = y := by ext i;unfold l;ring
    have neq : l ≠ d := fun h => hne (eq.symm.trans (by rw [h];rfl))
    have t := j l neq
    have i := centered_ridge_loss M hM p u r d hd
    have k := centered_ridge_loss M hM p u r l hl
    dsimp only at i k ⊢
    rw [eq] at k
    change (p-Mᵀ *ᵥ (fun i => u+d i)) ⬝ᵥ (p-Mᵀ *ᵥ (fun i => u+d i)) +
      r*((fun i => u+d i) ⬝ᵥ (fun i => u+d i)) < _
    rw [i,k]; exact add_lt_add_left t _
  · have h : ∑ _ : I, u*u = u := by rw [← Finset.sum_mul,hn,one_mul]
    have e' : ∑ i, d i*d i = ∑ k, z k * z k := rotation U hu z z
    change (fun i => u+d i) ⬝ᵥ (fun i => u+d i) = _
    simp only [dotProduct,add_mul,mul_add,Finset.sum_add_distrib,h,e',sq]
    rw [← Finset.mul_sum,← Finset.sum_mul,hd];ring
  · rw [b,rotation V hv];simp only [dotProduct,sq]

end
end BeyondFit
