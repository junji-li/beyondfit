import BeyondFit.Base
/-! A.4, B.1. Work in each orthogonal block of the sum-one hyperplane.
The unused orthogonal complement contributes only its squared norm penalty. -/
namespace BeyondFit

noncomputable def root (s x r : ℝ) := s*x/(s^2+r)

theorem ridge_gap (s x r z : ℝ) (hr : 0 < r) :
    (x-s*z)^2+r*z^2-((x-s*root s x r)^2+r*(root s x r)^2) =
      (s^2+r)*(z-root s x r)^2 := by
  have hd : s^2+r ≠ 0 := by positivity
  unfold root
  field_simp
  ring

theorem ridge_unique (s x r z : ℝ) (hr : 0 < r) (hz : z ≠ root s x r) :
    (x-s*root s x r)^2+r*(root s x r)^2 < (x-s*z)^2+r*z^2 := by
  rw [← sub_pos, ridge_gap _ _ _ _ hr]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz))

theorem ridge_foc (s x r : ℝ) (hr : 0 < r) :
    s*(x-s*root s x r) = r*root s x r ∧
    x-s*root s x r = r/(s^2+r)*x := by
  have hd : s^2+r ≠ 0 := by positivity
  unfold root
  constructor <;> field_simp <;> ring

theorem labelled (s z r u : ℝ) (hs : 0 < s) (hf : s*u = r*z) :
    u = r*z/s := by rw [← hf, mul_div_cancel_left₀ _ hs.ne']

theorem block_norm {K : Type} [Fintype K] (s r : ℝ) (a : K → ℝ)
    (hr : 0 < r) :
    (∑ i, (a i-s*root s (a i) r)^2) = (r/(s^2+r))^2 * ∑ i, a i^2 ∧
    (∑ i, (root s (a i) r)^2) = (s/(s^2+r))^2 * ∑ i, a i^2 := by
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
      rw [(ridge_foc s (a i) r hr).2, mul_pow]
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold root; ring

theorem one_dimensional (x z A B : ℝ) (hx : x^2=A^2) (hz : z^2=B^2) :
    x*z = A*B ∨ x*z = -(A*B) :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [mul_pow, hx, hz, mul_pow])

theorem plane (A B ρ : ℝ) (hρ : |ρ| ≤ 1) :
    ∃ x y z w : ℝ, x^2+y^2=A^2 ∧ z^2+w^2=B^2 ∧ x*z+y*w=ρ*(A*B) := by
  obtain ⟨h,k⟩ := abs_le.mp hρ
  have hsq : 0 ≤ 1-ρ^2 := by nlinarith
  refine ⟨A,0,B*ρ,B*√(1-ρ^2),by ring,?_,by ring⟩
  rw [mul_pow B (√_), Real.sq_sqrt hsq]; ring

theorem interior {K : Type} [Fintype K] (a : K → ℝ) (i : K) (u : ℝ)
    (hu : 0 < u) (h : ∑ j, a j^2 < u^2) : 0 < u+a i := by
  have t : a i^2 ≤ ∑ j, a j^2 :=
    Finset.single_le_sum (f := fun j => a j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem independent_image {A B : Type} (k : A → ℝ) (w : B → ℝ) (Γ x : ℝ) :
    (∃ a b δ, |δ| ≤ Γ ∧ k a+w b+δ=x) ↔
    ∃ u ∈ Set.range k, ∃ v ∈ Set.range w, |x-u-v| ≤ Γ := by
  constructor
  · rintro ⟨a,b,δ,h,rfl⟩
    exact ⟨k a,⟨a,rfl⟩,w b,⟨b,rfl⟩,by ring_nf; simpa using h⟩
  · rintro ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,h⟩
    exact ⟨a,b,x-k a-w b,h,by ring⟩

theorem gap_iff (k H Γ : ℝ) (hH : 0 ≤ H) :
    (∃ x : ℝ, |x-(k-H)| ≤ Γ ∧ |x-(k+H)| ≤ Γ) ↔ H ≤ Γ := by
  simp only [abs_le]
  constructor
  · rintro ⟨x,⟨_,h⟩,k',_⟩; linarith
  · intro h; exact ⟨k,by constructor <;> linarith,by constructor <;> linarith⟩

theorem envelopes (K k R : ℝ) (hk : |k| ≤ K) :
    -K-R ≤ k-R ∧ k+R ≤ K+R ∧
    ((K+R)-(-K-R))-((k+R)-(k-R))=2*K ∧ (K+R)-(k+R)=K-k := by
  obtain ⟨h,g⟩ := abs_le.mp hk
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem effect_compensation (t g h δ : ℝ) :
    (h+δ)+(t+g-(h+δ))-g=t ∧ (h+δ-g)-(h-g)=δ := by constructor <;> ring

noncomputable def oracle (g : ℝ) := ((1/4)/(8*g+1/4))*((1/10)/(8*g+1/10))

theorem oracle_face :
    (3:ℝ)/5*2/(2+1/10)>1/2 ∧
    (3/5-3/5*2/(2+1/4))*(3/5-1/2) = (1:ℝ)/150 ∧
    (let p := (0.25-0.0001)/(1-0.0001)
     let B := 0.36*(p*oracle 1 + (1-p)*oracle 0.0001)
     0.26706 < B ∧ B < 0.26707) := by norm_num [oracle]

theorem oracle_twins :
    let v := 0.005*(oracle 0.003-oracle 1)/(0.15*oracle 0.03)
    let b := fun s : ℝ => s*0.005*oracle 1+0.15*v*oracle 0.03-s*0.005*oracle 0.003
    b 1 = 0 ∧ 0.007354393 < b (-1) ∧ b (-1) < 0.007354395 ∧
    (0.1*0.05+0.15*v-0.1*0.05) = (-0.1*0.05+0.15*v+0.1*0.05) := by
  norm_num [oracle]

end BeyondFit
