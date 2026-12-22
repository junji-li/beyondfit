import BeyondFit.Panel
/-! A.1. Derive the regression score at any minimizer by perturbing
the fit in the residualized treatment direction. -/
namespace BeyondFit
variable {I T : Type} [Fintype I] [Fintype T]

theorem perturb_score {S : Type} [Fintype S] (π R E : S → ℝ)
    (hd : 0 < ∑ s, π s * R s ^ 2)
    (opt : ∀ t : ℝ, ∑ s, π s * E s ^ 2 ≤ ∑ s, π s * (E s - t*R s)^2) :
    ∑ s, π s * E s * R s = 0 := by
  let n := ∑ s, π s * E s * R s
  let d := ∑ s, π s * R s ^ 2
  have score : ∀ t : ℝ, 0 ≤ d*t^2-2*t*n := by
    intro t
    have e : ∑ s, π s * (E s - t*R s)^2 =
        (∑ s, π s * E s ^ 2) + (d*t^2-2*t*n) := by
      unfold d n
      rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    linarith [opt t]
  change 0 < d at hd
  change n = 0
  have h := score (n/d)
  field_simp at h
  nlinarith [sq_nonneg n]

theorem centered_total (w D : I → ℝ) (d : ℝ)
    (hd : ∑ i, w i*D i = d) (hb : ∀ i, D i = 0 ∨ D i = 1) :
    ∑ i, w i * (D i-d)*D i = d*(1-d) := by
  calc
    _ = ∑ i, w i*D i*(1-d) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hb i with h|h <;> rw [h] <;> ring
    _ = _ := by rw [← Finset.sum_mul, hd]

theorem fitted_slope (w : I → ℝ) (v : T → ℝ) (D : I → ℝ) (P : T → ℝ)
    (d p τ : ℝ) (a : I → ℝ) (b : T → ℝ) (Y : I → T → ℝ)
    (hw : ∑ i, w i = 1) (hv : ∑ j, v j = 1)
    (hd : ∑ i, w i*D i = d) (hp : ∑ j, v j*P j = p)
    (hD : ∀ i, D i = 0 ∨ D i = 1) (hP : ∀ j, P j = 0 ∨ P j = 1)
    (h : 0 < d*(1-d)*(p*(1-p)))
    (opt : ∀ t : ℝ,
      ∑ s : I × T, w s.1 * v s.2 * (Y s.1 s.2-(a s.1+b s.2)-τ*D s.1*P s.2)^2 ≤
      ∑ s : I × T, w s.1 * v s.2 * ((Y s.1 s.2-(a s.1+b s.2)-τ*D s.1*P s.2)-
        t*((D s.1-d)*(P s.2-p)))^2) :
    τ = contrast (fun i => w i*(D i-d)) (fun j => v j*(P j-p)) Y / (d*(1-d)*(p*(1-p))) := by
  let R := fun s : I × T => (D s.1-d)*(P s.2-p)
  let π := fun s : I × T => w s.1*v s.2
  let E := fun s : I × T => Y s.1 s.2-(a s.1+b s.2)-τ*D s.1*P s.2
  have den : (∑ s, π s * R s ^ 2) = d*(1-d)*(p*(1-p)) := by
    rw [Fintype.sum_prod_type, ← bernoulli_second w D d hw hd hD,
      ← bernoulli_second v P p hv hp hP,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; unfold π R; ring
  have e := perturb_score π R E (den.symm ▸ h) opt
  have j := additive_zero _ _ a b (centered_sum w D d hw hd) (centered_sum v P p hv hp)
  have g : (∑ s, π s * E s * R s) =
      contrast (fun i => w i*(D i-d)) (fun j => v j*(P j-p)) Y -
      contrast (fun i => w i*(D i-d)) (fun j => v j*(P j-p)) (fun i j => a i+b j) -
      τ*(d*(1-d)*(p*(1-p))) := by
    rw [Fintype.sum_prod_type, ← centered_total w D d hd hD, ← centered_total v P p hp hP]
    unfold contrast
    rw [Finset.sum_mul, Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros; unfold π E R; ring
  rw [eq_div_iff h.ne']
  linarith

end BeyondFit
