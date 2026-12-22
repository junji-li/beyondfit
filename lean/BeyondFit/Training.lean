import BeyondFit.Shrinking
import BeyondFit.IID

namespace BeyondFit
open MeasureTheory Set Filter Topology
variable {Y : Type} [MeasurableSpace Y]

/-- Training errors are measured in units of ε. The common draw may
include any independent randomization used by the decision rule. -/
structure Draw (Y : Type) [MeasurableSpace Y] where
  u : Y → ℝ
  v : Y → ℝ
  w : Y → ℝ
  hu : Measurable u
  hv : Measurable v
  hw : Measurable w

variable (Z : Draw Y) (ε : ℕ → ℝ)
noncomputable def donor (n : ℕ) (y : Y) := 1+ε n*Z.u y
noncomputable def pre (n : ℕ) (y : Y) := 1/2+ε n*Z.v y
noncomputable def post (n : ℕ) (y : Y) := 1/2+ε n*Z.w y
noncomputable def alphaFit (n : ℕ) (y : Y) := fit (donor Z ε n y) (pre Z ε n y) 2
noncomputable def timeFit (n : ℕ) (y : Y) := fit (donor Z ε n y) (post Z ε n y) 2
noncomputable def truth (n : ℕ) (y : Y) :=
  visible 1 (1/2) (1/2) (alphaFit Z ε n y) (timeFit Z ε n y)
noncomputable def plug (n : ℕ) (y : Y) :=
  visible (donor Z ε n y) (pre Z ε n y) (post Z ε n y) (alphaFit Z ε n y) (timeFit Z ε n y)
noncomputable def offset (n : ℕ) (y : Y) :=
  forecast (donor Z ε n y) (pre Z ε n y) (post Z ε n y) (alphaFit Z ε n y) (timeFit Z ε n y) - 3/16
noncomputable def standardized (s : ℕ → ℝ) (n : ℕ) (y : Y) := offset Z ε n y / s n
noncomputable def gradient (y : Y) := (-1/16*Z.u y + 3/8*Z.v y + 3/8*Z.w y)/(3/2)

theorem training_ms (s : ℕ → ℝ) (n : ℕ) : Measurable (truth Z ε n) ∧
    Measurable (plug Z ε n) ∧ Measurable (standardized Z ε s n) ∧ Measurable (gradient Z) := by
  have hu := Z.hu
  have hv := Z.hv
  have hw := Z.hw
  have d : Measurable (donor Z ε n) := by unfold donor;fun_prop
  have x : Measurable (pre Z ε n) := by unfold pre;fun_prop
  have q : Measurable (post Z ε n) := by unfold post;fun_prop
  have a : Measurable (alphaFit Z ε n) := by unfold alphaFit fit clip;fun_prop
  have l : Measurable (timeFit Z ε n) := by unfold timeFit fit clip;fun_prop
  unfold truth plug standardized gradient visible offset forecast
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩

theorem training_limit (h : Tendsto ε atTop (𝓝 0)) (y : Y) :
    Tendsto (fun n => truth Z ε n y) atTop (𝓝 (1/16)) ∧
    Tendsto (fun n => plug Z ε n y) atTop (𝓝 (1/16)) ∧
    Tendsto (fun n => offset Z ε n y) atTop (𝓝 0) := by
  have lim : ∀ c x : ℝ, Tendsto (fun n => c+ε n*x) atTop (𝓝 c) := by
    intro c x; simpa using (h.mul_const x).const_add c
  have e := coupled_limits (lim 1 (Z.u y)) (lim (1/2) (Z.v y)) (lim (1/2) (Z.w y))
    one_pos (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<2)
  dsimp only at e
  rw [anchor.1,anchor.2.1,anchor.2.2.1] at e
  exact e

theorem no_clip {r : ℕ → ℝ} (h : Tendsto r atTop (𝓝 0)) (u v : ℝ) :
    ∀ᶠ n in atTop, fit (1+r n*u) (1/2+r n*v) 2 =
      (1+r n*u)*(1/2+r n*v)/(1+(1+r n*u)^2) := by
  let F := fun t : ℝ => (1+t*u)*(1/2+t*v)/(1+(1+t*u)^2)
  have c : Continuous F := by unfold F;fun_prop (disch := intro t; positivity)
  have e := (c.tendsto 0).comp h
  rw [show F 0 = 1/4 by unfold F;norm_num] at e
  filter_upwards [e.eventually_const_lt (by norm_num : (-1:ℝ)<1/4),
    e.eventually_lt_const (by norm_num : (1:ℝ)/4<1)] with n a b
  dsimp only [Function.comp_def,F] at a b
  unfold fit clip
  rw [show (1+r n*u)^2+2/2=1+(1+r n*u)^2 by ring,min_eq_right b.le,max_eq_right a.le]

theorem standardized_limit (hp : ∀ n, 0 < ε n) (h : Tendsto ε atTop (𝓝 0)) (y : Y) :
    Tendsto (fun n => standardized Z ε (fun i => 3/2*ε i) n y) atTop (𝓝 (gradient Z y)) := by
  apply ((iid_gradient (Z.u y) (Z.v y) (Z.w y) (fun n => (hp n).ne') h).div_const (3/2)).congr'
  filter_upwards [no_clip h (Z.u y) (Z.v y),no_clip h (Z.u y) (Z.w y)] with n a l
  unfold standardized offset alphaFit timeFit donor pre post
  rw [a,l,interior_forecast,div_div_eq_mul_div]
  ring

end BeyondFit
