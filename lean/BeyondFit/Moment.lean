import BeyondFit.Base
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
/-! D.2. No assumption about the size of the Gaussian density is needed
beyond a strictly positive small-ball coefficient on the selected slab. -/
namespace BeyondFit
open MeasureTheory Filter Topology

theorem pole_bound (x d w r c : ℝ) (hd : 0 < |d|) (hr : |d| ≤ r)
    (hx : c ≤ |x|) (hw : |w| * r ≤ c/2) :
    c/(2*r) ≤ |x/d-w| := by
  have hp := hd.trans_le hr
  have e : |x/d| ≤ |x/d-w| + |w| := by
    simpa using abs_add_le (x/d-w) w
  rw [abs_div] at e
  have k := (div_le_iff₀ hd).mp e
  have t := mul_le_mul_of_nonneg_left hr (add_nonneg (abs_nonneg (x/d-w)) (abs_nonneg w))
  rw [div_le_iff₀ (by positivity : 0 < 2*r)]
  linarith

theorem infinite_mae {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (XQ D W : Y → ℝ) (r : ℕ → ℝ) (A : ℕ → Set Y) (c p : ℝ)
    (hc : 0 < c) (hp : 0 < p) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0))
    (hm : ∀ n, MeasurableSet (A n)) (hprob : ∀ n, p*r n ≤ μ.real (A n))
    (ha : ∀ n, ∀ y ∈ A n, 0 < |D y| ∧ |D y| ≤ r n ∧ c ≤ |XQ y| ∧ |W y| * r n ≤ c/2) :
    ¬ Integrable (fun y => |XQ y/D y-W y|) μ := by
  intro hi
  let f := fun y => |XQ y/D y-W y|
  let g := fun n => (A n).indicator (fun _ => ENNReal.ofReal (c/(2*r n)))
  have h0 : (∫⁻ y, ENNReal.ofReal (f y) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hi.1 (ae_of_all μ fun _ => abs_nonneg _)).mpr hi
  have he : ∀ y, ∀ᶠ n in atTop, y ∉ A n := by
    intro y
    by_cases h : 0 < |D y|
    · filter_upwards [ht.eventually_lt_const h] with n hn hy
      exact (not_le.mpr hn) (ha n y hy).2.1
    · exact Eventually.of_forall fun n hy => h (ha n y hy).1
  have lim := tendsto_lintegral_of_dominated_convergence (μ:=μ) (F:=g) (f:=fun _ => 0)
    (fun y => ENNReal.ofReal (f y)) (fun n => measurable_const.indicator (hm n))
    (fun n => ae_of_all μ fun y => by
      by_cases h : y ∈ A n
      · obtain ⟨a,b,d,e⟩ := ha n y h
        simpa only [g, Set.indicator_of_mem h] using
          ENNReal.ofReal_le_ofReal (pole_bound _ _ _ _ _ a b d e)
      · simp [g,h]) h0 (ae_of_all μ fun y => by
        apply tendsto_const_nhds.congr'
        filter_upwards [he y] with n hn
        simp [g,hn])
  rw [lintegral_zero] at lim
  have lt : (0:ENNReal) < ENNReal.ofReal (c*p/2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const lt).exists
  unfold g at hn
  rw [lintegral_indicator_const (hm n)] at hn
  have e : ENNReal.ofReal (p*r n) ≤ μ (A n) := by
    simpa [measureReal_def,measure_ne_top] using ENNReal.ofReal_le_ofReal (hprob n)
  apply (not_le.mpr hn)
  have hn' := hr n
  calc
    _ = ENNReal.ofReal (c/(2*r n)) * ENNReal.ofReal (p*r n) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c/(2*r n))]
      congr 1; field_simp
    _ ≤ _ := mul_le_mul_right e _

end BeyondFit
