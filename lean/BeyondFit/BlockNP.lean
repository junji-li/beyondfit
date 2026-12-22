import BeyondFit.Blocks
import BeyondFit.Known
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y] (G : Block Y)

def loBlock (x : ℝ) := G.coord ⁻¹' Iic x
def hiBlock (x : ℝ) := G.coord ⁻¹' Ici x

theorem lo_ms (x : ℝ) : MeasurableSet (loBlock G x) := G.proj.measurable measurableSet_Iic
theorem hi_ms (x : ℝ) : MeasurableSet (hiBlock G x) := G.proj.measurable measurableSet_Ici
theorem lo_prob (m x : ℝ) : (G.law m).real (loBlock G x) = Phi (x-m) :=
  ((block_coordinate G m).measureReal_preimage measurableSet_Iic.nullMeasurableSet).trans
    (lower_mass m x)
theorem hi_prob (m x : ℝ) : (G.law m).real (hiBlock G x) = Phi (m-x) :=
  ((block_coordinate G m).measureReal_preimage measurableSet_Ici.nullMeasurableSet).trans
    (upper_mass m x)

theorem coordinate_compare (p q c : ℝ) (S : Set Y) (hS : MeasurableSet S)
    (h : ∀ x ∈ S, c - (G.coord x-p)^2/2 ≤ -((G.coord x-q)^2)/2) :
    Real.exp c * (G.law p).real S ≤ (G.law q).real S := by
  have e : ENNReal.ofReal (Real.exp c) * G.law p S ≤ G.law q S := by
    rw [G.shift p,G.shift q,withDensity_apply',withDensity_apply',
      ← lintegral_const_mul _ (show Measurable (fun a => ENNReal.ofReal (tilt p (G.coord a))) from ((tilt_meas p).comp G.proj.measurable).ennreal_ofReal)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,tilt,tilt,← mul_div_assoc,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [h x hx])) (Real.exp_pos _).le)
  have u := ENNReal.toReal_mono (measure_ne_top (G.law q) S) e
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at u
  exact u

theorem block_transfer (m n c : ℝ) (A H : Set (Y)) (hA : MeasurableSet A)
    (hH : MeasurableSet H)
    (onH : ∀ x ∈ H, c - ((G.coord x)-m)^2/2 ≤ -(((G.coord x)-n)^2)/2)
    (offH : ∀ x ∉ H, -c - ((G.coord x)-n)^2/2 ≤ -(((G.coord x)-m)^2)/2)
    (h : (G.law n).real H ≤ (G.law n).real A) :
    (G.law m).real H ≤ (G.law m).real A := by
  have e : Real.exp c * (G.law m).real (H \ A) ≤ (G.law n).real (H \ A) :=
    coordinate_compare G m n c _ (hH.diff hA) (fun x hx => onH x hx.1)
  have f : Real.exp (-c) * (G.law n).real (A \ H) ≤ (G.law m).real (A \ H) :=
    coordinate_compare G n m (-c) _ (hA.diff hH) (fun x hx => offH x hx.2)
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at f
  have de := measureReal_inter_add_sdiff (μ:=G.law m) (s:=H) hA
  have df := measureReal_inter_add_sdiff (μ:=G.law m) (s:=A) hH
  have ge := measureReal_inter_add_sdiff (μ:=G.law n) (s:=H) hA
  have gf := measureReal_inter_add_sdiff (μ:=G.law n) (s:=A) hH
  rw [inter_comm] at de ge
  have w : Real.exp c * (G.law m).real (H \ A) ≤
      Real.exp c * (G.law m).real (A \ H) := by linarith
  linarith [(mul_le_mul_iff_right₀ (Real.exp_pos c)).mp w]

theorem C2_block_lower (κ z : ℝ) (hk : 0 ≤ κ) (A B D : Set (Y))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : Phi z ≤ (G.law 0).real A) (hb : Phi z ≤ (G.law κ).real B)
    (hD : A ∩ B ⊆ D) :
    let q := max 0 (Phi (z-κ) - (1-Phi z))
    q ≤ (G.law 0).real D ∧ q ≤ (G.law κ).real D := by
  have u := block_transfer G 0 κ (κ*(κ-z)-κ^2/2) B (hiBlock G (κ-z)) hB (hi_ms G _)
    (by intro x hx; change κ-z ≤ (G.coord x) at hx; nlinarith)
    (by intro x hx; change ¬ κ-z ≤ (G.coord x) at hx; nlinarith)
    (by rw [hi_prob,show κ-(κ-z)=z by ring]; exact hb)
  have v := block_transfer G κ 0 (κ^2/2-κ*z) A (loBlock G z) hA (lo_ms G _)
    (by intro x hx; change (G.coord x) ≤ z at hx; nlinarith)
    (by intro x hx; change ¬ (G.coord x) ≤ z at hx; nlinarith)
    (by rw [lo_prob,sub_zero]; exact ha)
  rw [hi_prob,show 0-(κ-z)=z-κ by ring] at u
  rw [lo_prob] at v
  exact ⟨sharp_intersection _ A B D _ _ (by rw [probReal_compl_eq_one_sub hA]; linarith) u hD,
    sharp_intersection _ B A D _ _ (by rw [probReal_compl_eq_one_sub hB]; linarith) v
      (by rw [inter_comm];exact hD)⟩

/-- Include the first candidate on A and the second on B. The reported
set is their convex hull. When the gap is positive, the wide event is
exactly A ∩ B. The result includes κ=0 and the singleton regime. -/
theorem C2_block_attained (κ z : ℝ) :
    ∃ A B : Set (Y), MeasurableSet A ∧ MeasurableSet B ∧ A ∪ B = univ ∧
      Phi z ≤ (G.law 0).real A ∧ Phi z ≤ (G.law κ).real B ∧
      (G.law 0).real (A ∩ B) = max 0 (Phi (z-κ) - (1-Phi z)) ∧
      (G.law κ).real (A ∩ B) = max 0 (Phi (z-κ) - (1-Phi z)) := by
  by_cases h : κ ≤ 2*z
  · let A := loBlock G (Y:=Y) z
    let B := hiBlock G (Y:=Y) (κ-z)
    have un : A ∪ B = univ := eq_univ_of_forall fun x => (critical_regions κ z (G.coord x) h).1
    have e : (G.law 0).real A = Phi z := by unfold A;rw [lo_prob,sub_zero]
    have f : (G.law κ).real B = Phi z := by
      unfold B;rw [hi_prob,show κ-(κ-z)=z by ring]
    refine ⟨A,B,lo_ms G _,hi_ms G _,un,e.ge,f.ge,?_,?_⟩
    · apply np_attainment _ A B _ _ (hi_ms G _) un (by linarith)
      unfold B;rw [hi_prob];congr 1;ring
    · rw [inter_comm]
      apply np_attainment _ B A _ _ (lo_ms G _) (by rw [union_comm];exact un) (by linarith)
      exact lo_prob _ _ _
  · have k := Phi_mono (show z-κ ≤ -z by linarith)
    rw [Phi_symm] at k
    rw [max_eq_left (sub_nonpos.mpr k)]
    refine ⟨loBlock G (κ/2), (loBlock G (κ/2))ᶜ,lo_ms G _,(lo_ms G _).compl,
      union_compl_self _,?_,?_,?_,?_⟩
    · rw [lo_prob,sub_zero]; exact Phi_mono (by linarith)
    · rw [probReal_compl_eq_one_sub (lo_ms G _),lo_prob,show κ/2-κ= -(κ/2) by ring,
        Phi_symm,sub_sub_cancel];exact Phi_mono (by linarith)
    · simp
    · simp

theorem C2_block_width (κ z d : ℝ) (hk : 0 ≤ κ) (hd : 0 ≤ d)
    (b c w : Y → ℝ) (A B : Set (Y)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : Phi z ≤ (G.law 0).real A) (hb : Phi z ≤ (G.law κ).real B)
    (gap : ∀ y, d ≤ c y - b y) (diam : ∀ y ∈ A ∩ B, c y - b y ≤ w y)
    (hn : ∀ y, 0 ≤ w y) (i : Integrable w (G.law 0)) (j : Integrable w (G.law κ)) :
    npMass κ z ≤ (G.law 0).real {y | d ≤ w y} ∧
    npMass κ z ≤ (G.law κ).real {y | d ≤ w y} ∧
    d * npMass κ z ≤ ∫ y, w y ∂(G.law 0) ∧
    d * npMass κ z ≤ ∫ y, w y ∂(G.law κ) := by
  let D := {y | d ≤ w y}
  obtain ⟨u,v⟩ := C2_block_lower G κ z hk A B D hA hB ha hb
    (fun y hy => (gap y).trans (diam y hy))
  exact ⟨u,v,expected_width _ w D _ _ hd hn (fun _ h => h) i u,
    expected_width _ w D _ _ hd hn (fun _ h => h) j v⟩

theorem C2_block_interval (κ z d : ℝ) (hd : 0 < d)
    {b c : Y → ℝ} (hb : Measurable b) (hc : Measurable c) (gap : ∀ y, d ≤ c y - b y) :
    ∃ L U : Y → ℝ, Measurable L ∧ Measurable U ∧ (∀ y, L y ≤ U y) ∧
      Phi z ≤ (G.law 0).real {y | b y ∈ Icc (L y) (U y)} ∧
      Phi z ≤ (G.law κ).real {y | c y ∈ Icc (L y) (U y)} ∧
      (G.law 0).real {y | d ≤ U y-L y} = npMass κ z ∧
      (G.law κ).real {y | d ≤ U y-L y} = npMass κ z ∧
      (∀ y, U y-L y = 0 ∨ U y-L y = c y-b y) := by
  classical
  obtain ⟨A,B,hA,hB,hun,ha,hc',u,v⟩ := C2_block_attained G κ z
  let L := A.piecewise b c
  let U := B.piecewise c b
  have e : ∀ y, L y ≤ U y ∧ (b y ∈ Icc (L y) (U y) ↔ y ∈ A) ∧
      (c y ∈ Icc (L y) (U y) ↔ y ∈ B) ∧ (d ≤ U y-L y ↔ y ∈ A ∩ B) ∧
      (U y-L y = 0 ∨ U y-L y = c y-b y) := by
    intro y
    have h : y ∈ A ∨ y ∈ B := show y ∈ A ∪ B from hun.symm ▸ mem_univ y
    have t : b y < c y := by linarith [gap y]
    by_cases a : y ∈ A <;> by_cases q : y ∈ B <;>
      simp [L,U,a,q,t.le,t.ne,t.ne',not_le.mpr t,not_le.mpr hd,gap y]; tauto
  refine ⟨L,U,hb.piecewise hA hc,hc.piecewise hB hb,fun y => (e y).1,?_,?_,?_,?_,
    fun y => (e y).2.2.2.2⟩
  · rwa [show {y | b y ∈ Icc (L y) (U y)} = A by ext y;exact (e y).2.1]
  · rwa [show {y | c y ∈ Icc (L y) (U y)} = B by ext y;exact (e y).2.2.1]
  · rw [show {y | d ≤ U y-L y} = A ∩ B by ext y;exact (e y).2.2.2.1];exact u
  · rw [show {y | d ≤ U y-L y} = A ∩ B by ext y;exact (e y).2.2.2.1];exact v

end BeyondFit
