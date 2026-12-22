import BeyondFit.RankOne
/-! B.3. With raw row-major order, l=(1,-1,0)/2 and j=(-1,-1,2)/2.
Use a Kronecker product identity for the nine cells. -/
namespace BeyondFit
open Filter Topology
noncomputable def short (i : Fin 3) : ℝ :=
  if i.val = 0 then 1/2 else if i.val = 1 then -1/2 else 0
noncomputable def long (i : Fin 3) : ℝ := if i.val = 2 then 1 else -1/2

theorem contrasts_gram (a b c d : Fin 3 → ℝ) :
    (∑ i, ∑ j, (a i*b j)*(c i*d j)) = (∑ i, a i*c i)*(∑ j, b j*d j) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

theorem contrast_vectors :
    (∑ i, short i*short i) = 1/2 ∧ (∑ i, long i*long i) = 3/2 ∧
    (∑ i, short i*long i) = 0 ∧ (∑ i, long i*short i) = 0 := by
  norm_num [Fin.sum_univ_succ,short,long]

theorem variances :
    (∑ i, ∑ j, (short i*short j)*(short i*short j)) = 1/4 ∧
    (∑ i, ∑ j, (long i*short j)*(long i*short j)) = 3/4 ∧
    (∑ i, ∑ j, (short i*long j)*(short i*long j)) = 3/4 ∧
    (∑ i, ∑ j, (long i*long j)*(long i*long j)) = 9/4 := by
  obtain ⟨a,b,_,_⟩ := contrast_vectors
  norm_num [contrasts_gram,a,b]

noncomputable def scale (D : ℝ) := D*(D^2+2)/(1+D^2)^2
noncomputable def slope (D : ℝ) := (-3*D^3+D^2-5*D+3)/(4*(1+D^2)^2)

theorem interior_forecast (D X Q : ℝ) :
    forecast D X Q (D*X/(1+D^2)) (D*Q/(1+D^2)) = scale D * X * Q := by
  have hd : 1+D^2 ≠ 0 := by positivity
  unfold forecast scale
  field_simp
  ring

theorem exact_quotient (r u v w : ℝ) (hr : r ≠ 0) :
    (scale (1+r*u)*(1/2+r*v)*(1/2+r*w)-3/16)/r =
    u*slope (1+r*u)*(1/2+r*v)*(1/2+r*w) + (3/4)*(v/2+w/2+r*v*w) := by
  have e : ∀ x, scale x = (x-1)*slope x+3/4 := by
    intro x
    have hd : 1+x^2 ≠ 0 := by positivity
    unfold scale slope
    field_simp
    ring
  rw [e]
  field_simp
  ring

theorem iid_gradient {r : ℕ → ℝ} (u v w : ℝ) (hr : ∀ n, r n ≠ 0)
    (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (scale (1+r n*u)*(1/2+r n*v)*(1/2+r n*w)-3/16)/r n)
      atTop (𝓝 (-1/16*u+3/8*v+3/8*w)) := by
  simp_rw [exact_quotient _ _ _ _ (hr _)]
  let f := fun x : ℝ => u*slope (1+x*u)*(1/2+x*v)*(1/2+x*w) + (3/4)*(v/2+w/2+x*v*w)
  have cf : Continuous f := by
    unfold f slope
    fun_prop (disch := intro x; positivity)
  have e : f 0 = -1/16*u+3/8*v+3/8*w := by unfold f slope; norm_num; ring
  rw [← e]
  exact (cf.tendsto 0).comp h

theorem gradient_variance : (-1/16:ℝ)^2*(1/4)+(3/8)^2*(3/4)+(3/8)^2*(3/4)=217/1024 :=
  by norm_num

theorem budget_ceiling (q ξ failed certified falsePositive : ℝ)
    (h : 2*q ≤ falsePositive+failed) (b : falsePositive ≤ ξ)
    (c : certified+failed ≤ 1) : certified ≤ 1-2*q+ξ := by linarith

theorem default_noiseless :
    let B := visible 1 0.5 0.5 (fit 1 0.5 8) (fit 1 0.5 (8/10^12))
    0 < B ∧ B < 0.000000000001 := by norm_num [visible,fit,clip]

end BeyondFit
