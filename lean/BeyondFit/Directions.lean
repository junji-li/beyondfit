import BeyondFit.Attain
namespace BeyondFit
open Set

/-- Dimension is n+1. A single singular block contributes a fixed
nonnegative multiplier times a free inner product. -/
def blockRange (n : ℕ) (A B h : ℝ) : Set ℝ :=
  {x | ∃ a c : Fin (n+1) → ℝ, (∑ i, a i^2) = A^2 ∧
    (∑ i, c i^2) = B^2 ∧ h*(∑ i, a i*c i) = x}

def attainable (n : ℕ) (H : ℝ) : Set ℝ :=
  if n = 0 then {H,-H} else Icc (-H) H

noncomputable def embedTwo (n : ℕ) (x y : ℝ) : Fin (n+2) → ℝ :=
  Fin.cases x (Fin.cases y (fun _ => 0))

theorem embed_inner (n : ℕ) (x y z w : ℝ) :
    (∑ i, embedTwo n x y i * embedTwo n z w i) = x*z+y*w := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [embedTwo]; rfl

theorem block_exact (n : ℕ) (A B h : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hh : 0 ≤ h) :
    blockRange n A B h = attainable n (h*(A*B)) := by
  ext t
  cases n with
  | zero =>
    simp only [attainable,if_true,blockRange,mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨a,c,p,q,rfl⟩
      simp at p q ⊢
      rcases one_dimensional _ _ _ _ p q with e|e
      · exact Or.inl (Or.inl e)
      · exact Or.inr (by rw [e,mul_neg])
    · rintro (rfl|rfl)
      · exact ⟨fun _ => A,fun _ => B,by simp,by simp,by simp⟩
      · exact ⟨fun _ => A,fun _ => -B,by simp,by simp,by simp⟩
  | succ n =>
    simp only [blockRange,mem_ofPred_eq,attainable,Nat.succ_ne_zero,if_false,mem_Icc,← abs_le]
    constructor
    · rintro ⟨a,c,p,q,rfl⟩
      have g := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a c
      rw [p,q,← mul_pow] at g
      rw [abs_mul,abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (mul_nonneg ha hb)]
          using Real.sqrt_le_sqrt g) hh
    · intro e
      let H := h*(A*B)
      obtain ⟨ρ,k,z⟩ : ∃ ρ : ℝ, |ρ| ≤ 1 ∧ ρ*H=t := by
        by_cases u : H = 0
        · change |t| ≤ H at e
          rw [u] at e
          exact ⟨0,by simp,by rw [zero_mul,(abs_nonpos_iff.mp e)]⟩
        · have v : 0 < H := lt_of_le_of_ne (by unfold H;positivity) (Ne.symm u)
          exact ⟨t/H,by rw [abs_div,abs_of_pos v];exact (div_le_one v).mpr e,div_mul_cancel₀ _ u⟩
      obtain ⟨x,y,r,s,p,q,w⟩ := plane A B ρ k
      refine ⟨embedTwo n x y,embedTwo n r s,?_,?_,?_⟩
      · simp only [sq,embed_inner] at p ⊢;exact p
      · simp only [sq,embed_inner] at q ⊢;exact q
      · rw [embed_inner,w,← z];unfold H;ring

theorem ridge_pairing {K : Type} [Fintype K] (s r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (a c : K → ℝ) :
    (∑ i, (a i-s*root s (a i) r)*(c i-s*root s (c i) t)/s) =
      (r/(s^2+r)*(t/(s^2+t))/s)*(∑ i, a i*c i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [(ridge_foc s (a i) r hr).2,(ridge_foc s (c i) t ht).2]
  ring

theorem T1_image (n k : ℕ) (A B C D h w Γ x : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hh : 0 ≤ h) (hw : 0 ≤ w) (J : Set ℝ) :
    (∃ u ∈ blockRange n A B h, u ∈ J ∧ ∃ v ∈ blockRange k C D w,
      ∃ δ : ℝ, |δ| ≤ Γ ∧ u+v+δ = x) ↔
    ∃ u ∈ attainable n (h*(A*B)) ∩ J, ∃ v ∈ attainable k (w*(C*D)), |x-u-v| ≤ Γ := by
  rw [block_exact n _ _ _ ha hb hh,block_exact k _ _ _ hc hd hw]
  constructor
  · rintro ⟨u,a,b,v,c,δ,p,rfl⟩
    exact ⟨u,⟨a,b⟩,v,c,by ring_nf;simpa using p⟩
  · rintro ⟨u,⟨a,b⟩,v,c,p⟩
    exact ⟨u,a,b,v,c,x-u-v,p,by ring⟩

end BeyondFit
