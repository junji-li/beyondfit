import BeyondFit.Blocks
import BeyondFit.Margins
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y W : Type} [MeasurableSpace Y] [MeasurableSpace W]

noncomputable def trainingWorld (B : Block Y) (C : Block W) (m : ℝ) :=
  (B.law m).prod (C.law 0)

def panelDispute (C : Block W) (s : ℝ) (b c u : Y → ℝ) : Set (Y × W) :=
  (fun p : Y × W => (p.1,C.coord p.2)) ⁻¹' disagree s b c u

theorem panel_overlap (B : Block Y) (C : Block W) (κ : ℝ) (hk : 0 ≤ κ) :
    trainingWorld B C (-(κ/2)) ⊓ trainingWorld B C (κ/2) =
    (trainingWorld B C 0).withDensity (fun p => ENNReal.ofReal (weight κ (B.coord p.1))) := by
  have h : ∀ m, Measurable (fun y => ENNReal.ofReal (tilt m (B.coord y))) :=
    fun m => ((tilt_meas m).comp B.proj.measurable).ennreal_ofReal
  have g : ∀ m, Measurable (fun p : Y × W => tilt m (B.coord p.1)) :=
    fun m => (tilt_meas m).comp (B.proj.measurable.comp measurable_fst)
  unfold trainingWorld
  rw [B.shift (-(κ/2)),B.shift (κ/2),density_left _ _ (h _),density_left _ _ (h _),
    minimum_measure _ (g _) (g _)]
  apply withDensity_congr_ae
  filter_upwards with p
  simp only [tilt,sub_neg_eq_add,midpoint_ratio _ _ hk,weight]

theorem T3_cells (B : Block Y) (C : Block W) (κ s : ℝ) (hk : 0 ≤ κ) (hs : 0 < s)
    {b c u : Y → ℝ} (hb : Measurable b) (hc : Measurable c)
    (hu : Measurable u) (h : ∀ y, b y ≤ c y) :
    (trainingWorld B C (-(κ/2)) ⊓ trainingWorld B C (κ/2)).real (panelDispute C s b c u) =
    Real.exp (-(κ^2)/8) * ∫ y, Real.exp (-κ*|B.coord y|/2) *
      psi s ((c y-b y)/2) (u y) ∂(B.law 0) := by
  have z := B.proj.measurable
  have m : Measurable (fun y => weight κ (B.coord y)) := by unfold weight;fun_prop
  have e := disagree_ms s hb hc hu
  have a : MeasurableSet (panelDispute C s b c u) :=
    e.preimage (measurable_fst.prodMk (C.proj.measurable.comp measurable_snd))
  rw [panel_overlap _ _ κ hk,trainingWorld,weight_slice _ _ m
    (by intro y;unfold weight;positivity) a,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have k : (C.law 0).real (Prod.mk y ⁻¹' panelDispute C s b c u) =
      (normal 0).real (Prod.mk y ⁻¹' disagree s b c u) :=
    C.proj.measureReal_preimage (e.preimage measurable_prodMk_left).nullMeasurableSet
  rw [k,post_window _ hs _ _ _ y (h y),weight,mul_assoc]

theorem independent_sum (μ : Measure Y) (ν : Measure W) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {x : Y → ℝ} {y : W → ℝ}
    (hx : MeasurePreserving x μ std) (hy : MeasurePreserving y ν std)
    (a b v : ℝ) (hv : 0 < v) (e : a^2+b^2=v^2) :
    MeasurePreserving (fun p : Y × W => (a*x p.1+b*y p.2)/v) (μ.prod ν) std := by
  have g := combine_normal (a/v) (b/v) (by field_simp;linarith)
  have mx := hx.measurable
  have my := hy.measurable
  apply (g.comp (hx.prod hy)).congr (by fun_prop)
  filter_upwards with p
  simp only [Prod.map,Function.comp_def]
  ring

theorem residual_variances (σ N T : ℝ) (hn : 0 < N) (ht : 0 < T) :
    σ^2 + (σ/Real.sqrt N)^2 + (σ/Real.sqrt T)^2 = σ^2*(1+1/N+1/T) ∧
    σ^2*(1+1/N+1/T) + (σ/Real.sqrt (N*T))^2 = σ^2*(1+1/N)*(1+1/T) := by
  simp only [div_pow,Real.sq_sqrt hn.le,Real.sq_sqrt ht.le,
    Real.sq_sqrt (mul_nonneg hn.le ht.le)]
  constructor <;> field_simp; ring

end BeyondFit
