import BeyondFit.Simultaneous
namespace BeyondFit
open Matrix Set

/-- Appendix A.4. Select J = univ for the coarse image or a singleton
for the signed strong block. No optimization hypothesis is needed. -/
theorem T1 {I T : Type} [Fintype I] [Fintype T] (n k : ℕ)
    (U : Matrix I (Fin (n+1) ⊕ Fin (k+1)) ℝ)
    (V : Matrix T (Fin (n+1) ⊕ Fin (k+1)) ℝ)
    (s t r l u v A B C D Γ R x : ℝ) (J : Set ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (cu : ∀ i, ∑ j, U j i = 0) (cv : ∀ i, ∑ j, V j i = 0)
    (pu : 0 < u) (pv : 0 < v) (nu : ∑ _ : I, u = 1) (nv : ∑ _ : T, v = 1)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hl : 0 < l)
    (su : corSq s t r A C < u^2) (sv : corSq s t l B D < v^2)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    (∃ (a b : Fin (n+1) → ℝ) (c d : Fin (k+1) → ℝ),
      (∑ i, a i^2) = A^2 ∧ (∑ i, b i^2) = B^2 ∧ (∑ i, c i^2) = C^2 ∧
      (∑ i, d i^2) = D^2 ∧ component s r l a b ∈ J ∧
      realizes U V s t r l u v A B C D Γ R x a b c d) ↔
     ∃ y ∈ attainable n (shrinkPair s r l*(A*B)) ∩ J,
       ∃ z ∈ attainable k (shrinkPair t r l*(C*D)), |x-y-z| ≤ Γ := by
  rw [← T1_image n k A B C D (shrinkPair s r l) (shrinkPair t r l) Γ x ha hb hc hd
    (by unfold shrinkPair;positivity) (by unfold shrinkPair;positivity) J]
  have e := simultaneous U V s t r l u v A B C D Γ R x
  have pair : ∀ a b : Fin (n+1) → ℝ,
      component s r l a b = shrinkPair s r l * ∑ i, a i*b i :=
    fun a b => ridge_pairing s r l hr hl a b
  constructor
  · rintro ⟨a,b,c,d,p,q,j,o,h,f⟩
    rw [pair] at h
    exact ⟨_,⟨a,b,p,q,rfl⟩,h,_,⟨c,d,j,o,rfl⟩,
      (e a b c d hu hv cu cv pu pv nu nv hs ht hr hl su sv p q j o).mp f⟩
  · rintro ⟨_,⟨a,b,p,q,rfl⟩,h,_,⟨c,d,j,o,rfl⟩,f⟩
    exact ⟨a,b,c,d,p,q,j,o,by rw [pair];exact h,
      (e a b c d hu hv cu cv pu pv nu nv hs ht hr hl su sv p q j o).mpr f⟩

end BeyondFit
