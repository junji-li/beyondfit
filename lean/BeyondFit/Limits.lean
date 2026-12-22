import BeyondFit.RankOne
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! B.2–3. Coupling limits are pathwise. The bounded convergence argument
uses a common reference probability law for the standardized coordinates. -/
namespace BeyondFit
open MeasureTheory Filter Topology

theorem fit_limit {D X : ℕ → ℝ} {m x γ : ℝ} (hd : Tendsto D atTop (𝓝 m))
    (hx : Tendsto X atTop (𝓝 x)) (hg : 0 < γ) :
    Tendsto (fun n => fit (D n) (X n) γ) atTop (𝓝 (fit m x γ)) := by
  have e := (hd.mul hx).div ((hd.pow 2).add (tendsto_const_nhds (x := γ/2)))
    (show m^2 + γ/2 ≠ 0 by positivity)
  exact tendsto_const_nhds.max (tendsto_const_nhds.min e)

theorem coupled_limits {D X Q : ℕ → ℝ} {m x q γ δ : ℝ}
    (hd : Tendsto D atTop (𝓝 m)) (hx : Tendsto X atTop (𝓝 x))
    (hq : Tendsto Q atTop (𝓝 q)) (hm : 0 < m) (hg : 0 < γ) (hδ : 0 < δ) :
    let a := fun n => fit (D n) (X n) γ
    let l := fun n => fit (D n) (Q n) δ
    let b := visible m x q (fit m x γ) (fit m q δ)
    Tendsto (fun n => visible m x q (a n) (l n)) atTop (𝓝 b) ∧
    Tendsto (fun n => visible (D n) (X n) (Q n) (a n) (l n)) atTop (𝓝 b) ∧
    Tendsto (fun n => forecast (D n) (X n) (Q n) (a n) (l n) -
      forecast m x q (fit m x γ) (fit m q δ)) atTop (𝓝 0) := by
  have ha := fit_limit hd hx hg
  have hl := fit_limit hd hq hδ
  refine ⟨?_,?_,?_⟩
  · exact ((tendsto_const_nhds.sub (ha.const_mul m)).mul
      (tendsto_const_nhds.sub (hl.const_mul m))).div_const _
  · exact ((hx.sub (hd.mul ha)).mul (hq.sub (hd.mul hl))).div hd hm.ne'
  · simpa only [forecast,sub_self] using
      ((((ha.mul hq).add (hl.mul hx)).sub ((hd.mul ha).mul hl)).sub
        (tendsto_const_nhds (x:=forecast m x q (fit m x γ) (fit m q δ))))

theorem signed_eventually {b v t : ℕ → ℝ} {c a : ℝ}
    (hb : Tendsto b atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 c))
    (ht : Tendsto t atTop (𝓝 a)) (h : a ≠ c) :
    ∀ᶠ n in atTop, (b n < t n ↔ v n < t n) := by
  rcases lt_or_gt_of_ne h with h|h
  · filter_upwards [ht.eventually_lt hb h, ht.eventually_lt hv h] with n hn kn
    exact iff_of_false (not_lt.mpr hn.le) (not_lt.mpr kn.le)
  · filter_upwards [hb.eventually_lt ht h, hv.eventually_lt ht h] with n hn kn
    exact iff_of_true hn kn

theorem selected_limit {f p : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => f n / p n) atTop (𝓝 0) := by
  have e := hf.div hp ha.ne'
  rw [zero_div] at e
  exact e

theorem conditional_tv (x y a b v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hy : 0 ≤ y) (hy' : y ≤ b) (h : |x-y| ≤ v) (k : |a-b| ≤ v) :
    |x/a-y/b| ≤ 2*v/a := by
  have g : |(b-a)*(y/b)| ≤ v := by
    rw [abs_mul,abs_sub_comm,abs_of_nonneg (div_nonneg hy hb.le)]
    exact (mul_le_mul k ((div_le_one hb).mpr hy') (div_nonneg hy hb.le)
      ((abs_nonneg _).trans k)).trans (by simp)
  rw [show x/a-y/b = ((x-y)+(b-a)*(y/b))/a by field_simp; ring,
    abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) ha.le

theorem compensate_interval (t b Γ j₁ j₂ low high : ℝ)
    (h : 0 < j₁) (k : j₂ < b-Γ) (ht : t ∈ Set.Icc j₁ j₂)
    (hl : |low-(b-Γ)| ≤ min j₁ (b-Γ-j₂)/2)
    (hu : |high-(-b+Γ)| ≤ min j₁ (b-Γ-j₂)/2) :
    t < low ∧ high < t := by
  obtain ⟨l,u⟩ := ht
  have a := (abs_le.mp hl).1
  have d := (abs_le.mp hu).2
  constructor <;> linarith [min_le_left j₁ (b-Γ-j₂),min_le_right j₁ (b-Γ-j₂)]

theorem overlap_limit {h : ℕ → ℝ} {a : ℝ} (z : ℝ) (hh : Tendsto h atTop (𝓝 a)) :
    Tendsto (fun n => Real.exp (-(h n)^2/2-|h n*z|)) atTop
      (𝓝 (Real.exp (-a^2/2-|a*z|))) :=
  ((((hh.pow 2).neg.div_const 2).sub (hh.mul_const z).abs)).rexp

theorem bounded_mean {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    (F : ℕ → Y → ℝ) (f : Y → ℝ)
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n y, F n y ∈ Set.Icc (0:ℝ) 1)
    (hf : Measurable f) (h : ∀ y, f y ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have g := tendsto_lintegral_of_dominated_convergence (μ:=μ)
    (F := fun n y => ENNReal.ofReal (F n y)) (f := fun y => ENNReal.ofReal (f y))
    (fun _ => 1) (fun n => (hm n).ennreal_ofReal)
    (fun n => ae_of_all μ fun y => ENNReal.ofReal_le_one.mpr (hb n y).2)
    (by simp) (ht.mono fun _ hy => ENNReal.tendsto_ofReal hy)
  have he : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ => 1)
      (fun y => ENNReal.ofReal_le_one.mpr (h y).2)) (by simp)
  have e := (ENNReal.tendsto_toReal he).comp g
  have eF : ∀ n, (∫ y, F n y ∂μ) = (∫⁻ y, ENNReal.ofReal (F n y) ∂μ).toReal :=
    fun n => integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun y => (hb n y).1) (hm n).aestronglyMeasurable
  simp_rw [eF, integral_eq_lintegral_of_nonneg_ae (f:=f) (ae_of_all μ fun y => (h y).1)
    hf.aestronglyMeasurable]
  exact e

end BeyondFit
