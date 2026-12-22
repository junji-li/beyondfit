import BeyondFit.Projection
namespace BeyondFit
open MeasureTheory
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- A target shock and the eight donor shocks at one observation.
No restrictions on dependence between different observations are used. -/
structure Shocks (μ : Measure Y) where
  η : Y → ℝ
  ε : Row → Y → ℝ
  target : Integrable η μ
  donors : ∀ i, Integrable (ε i) μ
  centered : ∫ y, η y ∂μ = 0
  zero : ∀ i, ∫ y, ε i y ∂μ = 0
  variance : Integrable (fun y => η y ^ 2) μ
  pair : ∀ i j, Integrable (fun y => ε i y * ε j y) μ
  cov : ∀ i j, (∫ y, ε i y * ε j y ∂μ) = if i=j then 0.1 else 0
  cross : ∀ i, Integrable (fun y => η y * ε i y) μ
  orth : ∀ i, ∫ y, η y * ε i y ∂μ = 0

theorem population_square (N : Shocks μ) (w : Row → ℝ) (b : ℝ) :
    (∫ y, (b+N.η y - ∑ i, w i*N.ε i y)^2 ∂μ) =
      b^2 + (∫ y, N.η y^2 ∂μ) + 0.1 * ∑ i, w i^2 := by
  let e := fun y => ∑ i, w i*N.ε i y
  have hi : Integrable e μ := integrable_finsetSum _ (fun i _ => (N.donors i).const_mul _)
  have he : ∫ y, e y ∂μ = 0 := by
    unfold e
    rw [integral_finsetSum _ (fun i _ => (N.donors i).const_mul _)]
    simp [integral_const_mul,N.zero]
  have hx : (fun y => N.η y * e y) = fun y => ∑ i, w i*(N.η y*N.ε i y) := by
    ext y; unfold e; simp only [Finset.mul_sum,mul_left_comm (N.η y)]
  have hc : Integrable (fun y => N.η y * e y) μ := hx ▸
    integrable_finsetSum _ (fun i _ => (N.cross i).const_mul (w i))
  have ho : ∫ y, N.η y*e y ∂μ = 0 := by
    rw [hx,integral_finsetSum _ (fun i _ => (N.cross i).const_mul _)]
    simp [integral_const_mul,N.orth]
  have hs : Integrable (fun y => e y^2) μ := by
    unfold e
    simp only [sq,Finset.sum_mul,Finset.mul_sum]
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    simpa only [mul_mul_mul_comm (w j) (w i)] using (N.pair j i).const_mul (w j*w i)
  have hm := noise_penalty μ N.ε w 0.1 N.pair N.cov
  change (∫ y, e y ^ 2 ∂μ) = _ at hm
  change (∫ y, (b+N.η y-e y)^2 ∂μ) = _
  simp_rw [show ∀ y, (b+N.η y-e y)^2 = b^2 + N.η y^2 + e y^2 +
    2*b*N.η y - 2*b*e y - 2*(N.η y*e y) from fun y => by ring]
  have j : Integrable (fun y => b^2+N.η y^2) μ := (integrable_const _).add N.variance
  have l : Integrable (fun y => b^2+N.η y^2+e y^2) μ := j.add hs
  have a : Integrable (fun y => b^2+N.η y^2+e y^2+2*b*N.η y) μ := l.add (N.target.const_mul _)
  have d : Integrable (fun y => b^2+N.η y^2+e y^2+2*b*N.η y-2*b*e y) μ :=
    a.sub (hi.const_mul _)
  rw [integral_sub d (hc.const_mul 2),
    integral_sub a (hi.const_mul (2*b)),
    integral_add l (N.target.const_mul (2*b)),integral_add j hs,
    integral_add (integrable_const _) N.variance,integral_const,hm,integral_const_mul,
    integral_const_mul,integral_const_mul,N.centered,he,ho]
  simp

def popCost (N : Row → Shocks μ) (g h r x y z k : ℝ) (w : Row → ℝ) :=
  (∑ i : Row, ∫ a, ((x-exposure w sx)*sx i + Real.sqrt g*(y-exposure w sy)*sy i +
    Real.sqrt h*(z-exposure w sz)*sz i + k + (N i).η a -
    ∑ j, w j*(N i).ε j a)^2 ∂μ)/8 + r*(∑ j, w j^2)

theorem pop_reduce (N : Row → Shocks μ) (g h r x y z k : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (w : Row → ℝ) :
    popCost N g h r x y z k w = oracleLoss g h (r+0.1) x y z w + k^2 +
      (∑ i : Row, ∫ a, (N i).η a^2 ∂μ)/8 := by
  have f : ∀ a b c : ℝ, (∑ i : Row, (a*sx i+b*sy i+c*sz i+k)^2)/8 =
      cubeMSE a b c + k^2 := by
    intro a b c
    rw [cube_energy]
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,sx,sy,sz,signBit];ring
  unfold popCost
  simp_rw [population_square,Finset.sum_add_distrib]
  rw [add_div,add_div,f,← signal_loss _ _ _ _ _ _ hg hh]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast;ring

def PopBest (g h r x y z : ℝ) (u : Row → ℝ) : Prop :=
  (∑ i, u i) = 1 ∧ (∀ i, 0 ≤ u i) ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (N : Row → Shocks ν) (k : ℝ) (w : Row → ℝ), (∑ i, w i) = 1 → (∀ i, 0 ≤ w i) →
    popCost N g h r x y z 0 u ≤ popCost N g h r x y z k w

theorem pop_best (g h r x y z : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) (u : Row → ℝ)
    (hu : ∑ i, u i = 1) (hn : ∀ i, 0 ≤ u i)
    (hs : ∀ w, (∑ i, w i) = 1 → (∀ i, 0 ≤ w i) →
      oracleLoss g h (r+0.1) x y z u ≤ oracleLoss g h (r+0.1) x y z w) :
    PopBest g h r x y z u := by
  refine ⟨hu,hn,?_⟩
  intro Ω _ ν _ N k w hw hp
  rw [pop_reduce _ _ _ _ _ _ _ _ hg hh,pop_reduce _ _ _ _ _ _ _ _ hg hh]
  linarith only [hs w hw hp,sq_nonneg k]

end
end BeyondFit
