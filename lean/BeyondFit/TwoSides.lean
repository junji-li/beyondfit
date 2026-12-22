import BeyondFit.Learning
namespace BeyondFit
open Matrix
noncomputable section

def corSq (s t r A C : ℝ) := (s/(s^2+r))^2*A^2 + (t/(t^2+r))^2*C^2
def fitSq (s t r A C : ℝ) := (r/(s^2+r))^2*A^2 + (r/(t^2+r))^2*C^2
def shrinkPair (s r l : ℝ) := r/(s^2+r)*(l/(s^2+l))/s

variable {I T K W : Type} [Fintype I] [Fintype T] [Fintype K] [Fintype W]
  [DecidableEq K] [DecidableEq W]

def sideSummary (M : Matrix I T ℝ) (p : T → ℝ) (w : I → ℝ) (s t r u A C : ℝ) : Prop :=
  strictRidge M p r w ∧ p ⬝ᵥ p = A^2+C^2 ∧ w ⬝ᵥ w = u+corSq s t r A C ∧
  (p-Mᵀ *ᵥ w) ⬝ᵥ (p-Mᵀ *ᵥ w) = fitSq s t r A C

def spectrum2 (K W : Type) (s t : ℝ) : K ⊕ W → ℝ :=
  Sum.elim (fun _ => s) (fun _ => t)

theorem two_learning (U : Matrix I (K ⊕ W) ℝ) (V : Matrix T (K ⊕ W) ℝ)
    (s t r u A C : ℝ) (a : K → ℝ) (c : W → ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) (hr : 0 < r)
    (hc : ∀ k, ∑ i, U i k = 0) (hp : 0 < u) (hn : ∑ _ : I, u = 1)
    (hs : corSq s t r A C < u^2) (ha : ∑ i, a i^2 = A^2) (hb : ∑ i, c i^2 = C^2) :
    let d := spectrum2 K W s t
    let z := Sum.elim a c
    let w := learned U d z r u
    sideSummary (U * diagonal d * Vᵀ) (V *ᵥ z) w s t r u A C ∧
    Uᵀ *ᵥ w = fun i => root (d i) (z i) r := by
  intro d z w
  have p : (∑ i, (root (d i) (z i) r)^2) = corSq s t r A C := by
    simp only [Fintype.sum_sum_type,d,z,spectrum2,Sum.elim_inl,Sum.elim_inr,
      (block_norm s r a hr).2,(block_norm t r c hr).2,ha,hb];rfl
  obtain ⟨e,g,h,_,b⟩ := side_learning U V d z r u hu hv hr hc hp hn (p.trans_lt hs)
  refine ⟨⟨e,?_,h.trans (congrArg (u+·) p),b.trans ?_⟩,g⟩
  · rw [rotation V hv]
    simp only [dotProduct,Fintype.sum_sum_type,z,Sum.elim_inl,Sum.elim_inr,← sq,ha,hb]
  · simp only [resid,Fintype.sum_sum_type,d,z,spectrum2,Sum.elim_inl,Sum.elim_inr,
      (block_norm s r a hr).1,(block_norm t r c hr).1,ha,hb];rfl

variable {L : Type} [Fintype L] [DecidableEq L]
theorem physical_pair (U : Matrix I L ℝ) (V : Matrix T L ℝ) (s a c : L → ℝ)
    (r l : ℝ) (w : I → ℝ) (v : T → ℝ) (hs : ∀ i, 0 < s i)
    (hw : Uᵀ *ᵥ w = fun i => root (s i) (a i) r)
    (hv : Vᵀ *ᵥ v = fun i => root (s i) (c i) l) :
    let M := U * diagonal s * Vᵀ
    let g := w ⬝ᵥ (U *ᵥ c) + (V *ᵥ a) ⬝ᵥ v - w ⬝ᵥ (M *ᵥ v)
    let h := (fun i => a i/√(s i)) ⬝ᵥ (fun i => c i/√(s i))
    h-g = ∑ i, resid s a r i * resid s c l i / s i := by
  intro M g h
  have f := normalized_pair s a c hs
  change h = _ at f
  unfold g M
  rw [f,dotProduct_mulVec w,← mulVec_transpose,hw,dotProduct_comm (V *ᵥ a) v,
    dotProduct_mulVec v,← mulVec_transpose,hv,← mulVec_mulVec,← mulVec_mulVec,hv,
    dotProduct_mulVec w,← mulVec_transpose,hw]
  simp only [dotProduct,mulVec_diagonal,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold resid
  have k := (hs i).ne'
  field_simp;ring

end
end BeyondFit
