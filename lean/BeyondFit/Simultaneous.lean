import BeyondFit.TwoSides
namespace BeyondFit
open Matrix Set
noncomputable section

variable {I T K W : Type} [Fintype I] [Fintype T] [Fintype K] [Fintype W]
  [DecidableEq K] [DecidableEq W]

def component {L : Type} [Fintype L] (s r l : ℝ) (a b : L → ℝ) :=
  ∑ i, (a i-s*root s (a i) r)*(b i-s*root s (b i) l)/s

/-- Both margins live on a common control block. The fitted weights are
required to solve the sum-one problems at that very signal. The final
two equations fix the observed report R and the structural target x. -/
def realizes (U : Matrix I (K ⊕ W) ℝ) (V : Matrix T (K ⊕ W) ℝ)
    (s t r l u v A B C D Γ R x : ℝ) (a b : K → ℝ) (c d : W → ℝ) : Prop :=
  let σ := spectrum2 K W s t
  let α := Sum.elim a c
  let β := Sum.elim b d
  let M := U * diagonal σ * Vᵀ
  let p := V *ᵥ α
  let q := U *ᵥ β
  let w := learned U σ α r u
  let z := learned V σ β l v
  let g := w ⬝ᵥ q + p ⬝ᵥ z - w ⬝ᵥ (M *ᵥ z)
  let L := U * diagonal (fun i => √(σ i))
  let F := V * diagonal (fun i => √(σ i))
  let m := fun i => α i/√(σ i)
  let n := fun i => β i/√(σ i)
  L * Fᵀ = M ∧ F *ᵥ m = p ∧ L *ᵥ n = q ∧
    sideSummary M p w s t r u A C ∧ sideSummary Mᵀ q z s t l v B D ∧
    ∃ δ τ, |δ| ≤ Γ ∧ m ⬝ᵥ n + δ + τ - g = R ∧ m ⬝ᵥ n + δ - g = x

theorem simultaneous (U : Matrix I (K ⊕ W) ℝ) (V : Matrix T (K ⊕ W) ℝ)
    (s t r l u v A B C D Γ R x : ℝ) (a b : K → ℝ) (c d : W → ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1)
    (cu : ∀ k, ∑ i, U i k = 0) (cv : ∀ k, ∑ i, V i k = 0)
    (pu : 0 < u) (pv : 0 < v) (nu : ∑ _ : I, u = 1) (nv : ∑ _ : T, v = 1)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hl : 0 < l)
    (su : corSq s t r A C < u^2) (sv : corSq s t l B D < v^2)
    (ha : ∑ i, a i^2 = A^2) (hb : ∑ i, b i^2 = B^2)
    (hc : ∑ i, c i^2 = C^2) (hd : ∑ i, d i^2 = D^2) :
    realizes U V s t r l u v A B C D Γ R x a b c d ↔
      ∃ δ : ℝ, |δ| ≤ Γ ∧ shrinkPair s r l*(∑ i, a i*b i) +
        shrinkPair t r l*(∑ i, c i*d i) + δ = x := by
  let σ := spectrum2 K W s t
  let α := Sum.elim a c
  let β := Sum.elim b d
  let M := U * diagonal σ * Vᵀ
  let w := learned U σ α r u
  let z := learned V σ β l v
  let g := w ⬝ᵥ (U *ᵥ β) + (V *ᵥ α) ⬝ᵥ z - w ⬝ᵥ (M *ᵥ z)
  let h := (fun i => α i/√(σ i)) ⬝ᵥ (fun i => β i/√(σ i))
  have hp : ∀ i, 0 < σ i := by rintro (i|i);exact hs;exact ht
  obtain ⟨e,f,j,_⟩ := factor_realization U V α β σ hp
  obtain ⟨p,q⟩ := two_learning U V s t r u A C a c hu hv hr cu pu nu su ha hc
  obtain ⟨m,n⟩ := two_learning V U s t l v B D b d hv hu hl cv pv nv sv hb hd
  have tr : Mᵀ = V * diagonal σ * Uᵀ := by
    unfold M;rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  have pair := physical_pair U V σ α β r l w z hp q n
  change h-g = _ at pair
  rw [Fintype.sum_sum_type] at pair
  change h-g = component s r l a b + component t r l c d at pair
  unfold component at pair
  rw [ridge_pairing s r l hr hl, ridge_pairing t r l hr hl] at pair
  unfold shrinkPair
  rw [← pair]
  constructor
  · rintro ⟨_,_,_,_,_,δ,τ,k,_,o⟩
    change h+δ-g=x at o
    exact ⟨δ,k,by linarith only [o]⟩
  · rintro ⟨δ,k,o⟩
    refine ⟨e,f,j,p,?_,δ,R+g-(h+δ),k,(effect_compensation R g h δ).1,?_⟩
    · change sideSummary Mᵀ (U *ᵥ β) z s t l v B D
      rw [tr];exact m
    · change h+δ-g=x
      linarith only [o]

end
end BeyondFit
