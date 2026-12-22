import BeyondFit.Robust
namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]

/-- The two fixed offsets are in report units. The overlap is calculated
with the pointwise minimum of the two limiting standardized densities. -/
theorem T2_shifted (m P q γ δ r s ζ₁ ζ₂ : ℝ) (hm : 0 < m) (hp : 0 < P) (hq : 0 < q)
    (hg : 0 < γ) (hδ : 0 < δ) (hs : 0 < s) (Z : Draw Y)
    (ε : ℕ → ℝ) (h : Tendsto ε atTop (𝓝 0)) :
    let D := fun n y => m+ε n*Z.u y
    let X := fun n y => P+ε n*Z.v y
    let Q := fun n y => q+ε n*Z.w y
    let a := fun n y => fit (D n y) (X n y) γ
    let l := fun n y => fit (D n y) (Q n y) δ
    let g := forecast m P q (fit m P γ) (fit m q δ)
    let b := visible m P q (fit m P γ) (fit m q δ)
    let f := fun n y => visible m P q (a n y) (l n y)
    let v := fun n y => visible (D n y) (X n y) (Q n y) (a n y) (l n y)
    let d := fun n y => (forecast (D n y) (X n y) (Q n y) (a n y) (l n y)-g)/s
    ShiftGuarantee μ r s b (ζ₁/s) (ζ₂/s) f v d := by
  intro D X Q a l g b f v d
  have hb : 0 < b := by
    obtain ⟨i,_,hi,e⟩ := shrinkage m P γ hm.ne' hg
    obtain ⟨j,_,hj,k⟩ := shrinkage m q δ hm.ne' hδ
    unfold b visible
    rw [e,k]
    exact div_pos (mul_pos (by nlinarith) (by nlinarith)) hm
  have hu := Z.hu
  have hx := Z.hv
  have hw := Z.hw
  have md : ∀ n, Measurable (D n) := by intro n;unfold D;fun_prop
  have mx : ∀ n, Measurable (X n) := by intro n;unfold X;fun_prop
  have mq : ∀ n, Measurable (Q n) := by intro n;unfold Q;fun_prop
  have ma : ∀ n, Measurable (a n) := by intro n;unfold a fit clip;fun_prop
  have ml : ∀ n, Measurable (l n) := by intro n;unfold l fit clip;fun_prop
  apply robust_limit μ r s b _ _ hs hb _ _ _
    (by intro n;unfold f visible;fun_prop) (by intro n;unfold v visible;fun_prop)
    (by intro n;unfold d forecast;fun_prop)
  intro y
  have t : ∀ c x : ℝ, Tendsto (fun n => c+ε n*x) atTop (𝓝 c) := by
    intro c x;simpa using (h.mul_const x).const_add c
  obtain ⟨i,j,k⟩ := coupled_limits (t m (Z.u y)) (t P (Z.v y)) (t q (Z.w y)) hm hg hδ
  refine ⟨i,j,?_⟩
  have e := k.div_const s
  rw [zero_div] at e
  exact e

end BeyondFit
