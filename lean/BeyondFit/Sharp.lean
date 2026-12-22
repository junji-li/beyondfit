import BeyondFit.Slices
import BeyondFit.Testing

/-! C.2. Both distributions are specified, including the common ancillary
coordinates. A seed for randomized procedures can be included among them. -/
namespace BeyondFit
open MeasureTheory Set
open scoped ENNReal
variable {Y : Type} [MeasurableSpace Y]

theorem Phi_mono : Monotone Phi := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)

theorem Phi_symm (x : ℝ) : Phi (-x) = 1-Phi x := by
  have h : (normal 0).real (Ici x) = (normal 0).real (Ioi x) := by
    apply le_antisymm
    · have e := measureReal_union_le (μ:=normal 0) (Ioi x) {x}
      rw [Ioi_union_left,show (normal 0).real {x} = 0 from by rw [measureReal_def,normal_null];rfl,
        add_zero] at e
      exact e
    · exact measureReal_mono Ioi_subset_Ici_self
  rw [upper_mass,zero_sub,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic] at h
  exact h

noncomputable def experiment (μ : Measure Y) (m : ℝ) := μ.prod (normal m)
def leftCut (z : ℝ) : Set (Y × ℝ) := Prod.snd ⁻¹' Iic z
def rightCut (z : ℝ) : Set (Y × ℝ) := Prod.snd ⁻¹' Ici z

theorem left_ms (x : ℝ) : MeasurableSet (leftCut (Y:=Y) x) :=
  measurable_snd measurableSet_Iic
theorem right_ms (x : ℝ) : MeasurableSet (rightCut (Y:=Y) x) :=
  measurable_snd measurableSet_Ici

variable (μ : Measure Y) [IsProbabilityMeasure μ]
theorem exp_prob (m : ℝ) : IsProbabilityMeasure (experiment μ m) := by
  unfold experiment; infer_instance
attribute [instance] exp_prob

theorem left_prob (m x : ℝ) : (experiment μ m).real (leftCut x) = Phi (x-m) :=
  (marginal_second μ (normal m) measurableSet_Iic).trans (lower_mass m x)
theorem right_prob (m x : ℝ) : (experiment μ m).real (rightCut x) = Phi (m-x) :=
  (marginal_second μ (normal m) measurableSet_Ici).trans (upper_mass m x)

theorem transfer_cut (m n c : ℝ) (A H : Set (Y × ℝ)) (hA : MeasurableSet A)
    (hH : MeasurableSet H)
    (onH : ∀ x ∈ H, c - (x.2-m)^2/2 ≤ -((x.2-n)^2)/2)
    (offH : ∀ x ∉ H, -c - (x.2-n)^2/2 ≤ -((x.2-m)^2)/2)
    (h : (experiment μ n).real H ≤ (experiment μ n).real A) :
    (experiment μ m).real H ≤ (experiment μ m).real A := by
  have e : Real.exp c * (experiment μ m).real (H \ A) ≤ (experiment μ n).real (H \ A) :=
    compare_pair μ m n c _ (hH.diff hA) (fun x hx => onH x hx.1)
  have f : Real.exp (-c) * (experiment μ n).real (A \ H) ≤ (experiment μ m).real (A \ H) :=
    compare_pair μ n m (-c) _ (hA.diff hH) (fun x hx => offH x hx.2)
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at f
  have de := measureReal_inter_add_sdiff (μ:=experiment μ m) (s:=H) hA
  have df := measureReal_inter_add_sdiff (μ:=experiment μ m) (s:=A) hH
  have ge := measureReal_inter_add_sdiff (μ:=experiment μ n) (s:=H) hA
  have gf := measureReal_inter_add_sdiff (μ:=experiment μ n) (s:=A) hH
  rw [inter_comm] at de ge
  have w : Real.exp c * (experiment μ m).real (H \ A) ≤
      Real.exp c * (experiment μ m).real (A \ H) := by linarith
  linarith [(mul_le_mul_iff_right₀ (Real.exp_pos c)).mp w]

theorem C2_lower (κ z : ℝ) (hk : 0 ≤ κ) (A B D : Set (Y × ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : Phi z ≤ (experiment μ 0).real A) (hb : Phi z ≤ (experiment μ κ).real B)
    (hD : A ∩ B ⊆ D) :
    let q := max 0 (Phi (z-κ) - (1-Phi z))
    q ≤ (experiment μ 0).real D ∧ q ≤ (experiment μ κ).real D := by
  have u := transfer_cut μ 0 κ (κ*(κ-z)-κ^2/2) B (rightCut (κ-z)) hB (right_ms _)
    (by intro x hx; change κ-z ≤ x.2 at hx; nlinarith)
    (by intro x hx; change ¬ κ-z ≤ x.2 at hx; nlinarith)
    (by rw [right_prob,show κ-(κ-z)=z by ring]; exact hb)
  have v := transfer_cut μ κ 0 (κ^2/2-κ*z) A (leftCut z) hA (left_ms _)
    (by intro x hx; change x.2 ≤ z at hx; nlinarith)
    (by intro x hx; change ¬ x.2 ≤ z at hx; nlinarith)
    (by rw [left_prob,sub_zero]; exact ha)
  rw [right_prob,show 0-(κ-z)=z-κ by ring] at u
  rw [left_prob] at v
  exact ⟨sharp_intersection _ A B D _ _ (by rw [probReal_compl_eq_one_sub hA]; linarith) u hD,
    sharp_intersection _ B A D _ _ (by rw [probReal_compl_eq_one_sub hB]; linarith) v
      (by rw [inter_comm];exact hD)⟩

/-- Include the first candidate on A and the second on B. The reported
set is their convex hull. When the gap is positive, the wide event is
exactly A ∩ B. The result includes κ=0 and the singleton regime. -/
theorem C2_attained (κ z : ℝ) :
    ∃ A B : Set (Y × ℝ), MeasurableSet A ∧ MeasurableSet B ∧ A ∪ B = univ ∧
      Phi z ≤ (experiment μ 0).real A ∧ Phi z ≤ (experiment μ κ).real B ∧
      (experiment μ 0).real (A ∩ B) = max 0 (Phi (z-κ) - (1-Phi z)) ∧
      (experiment μ κ).real (A ∩ B) = max 0 (Phi (z-κ) - (1-Phi z)) := by
  by_cases h : κ ≤ 2*z
  · let A := leftCut (Y:=Y) z
    let B := rightCut (Y:=Y) (κ-z)
    have un : A ∪ B = univ := eq_univ_of_forall fun x => (critical_regions κ z x.2 h).1
    have e : (experiment μ 0).real A = Phi z := by unfold A;rw [left_prob,sub_zero]
    have f : (experiment μ κ).real B = Phi z := by
      unfold B;rw [right_prob,show κ-(κ-z)=z by ring]
    refine ⟨A,B,left_ms _,right_ms _,un,e.ge,f.ge,?_,?_⟩
    · apply np_attainment _ A B _ _ (right_ms _) un (by linarith)
      unfold B;rw [right_prob];congr 1;ring
    · rw [inter_comm]
      apply np_attainment _ B A _ _ (left_ms _) (by rw [union_comm];exact un) (by linarith)
      exact left_prob _ _ _
  · have k := Phi_mono (show z-κ ≤ -z by linarith)
    rw [Phi_symm] at k
    rw [max_eq_left (sub_nonpos.mpr k)]
    refine ⟨leftCut (κ/2), (leftCut (κ/2))ᶜ,left_ms _,(left_ms _).compl,
      union_compl_self _,?_,?_,?_,?_⟩
    · rw [left_prob,sub_zero]; exact Phi_mono (by linarith)
    · rw [probReal_compl_eq_one_sub (left_ms _),left_prob,show κ/2-κ= -(κ/2) by ring,
        Phi_symm,sub_sub_cancel];exact Phi_mono (by linarith)
    · simp
    · simp

end BeyondFit
