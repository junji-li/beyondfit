import BeyondFit.Base
/-! C.2–3. Probabilities are real masses of finite measures. D is the
event of sufficiently large diameter. NP ordering is proved by integration
of the signed excess density over any randomized acceptance region. -/
namespace BeyondFit
open MeasureTheory
variable {Y : Type} [MeasurableSpace Y]

theorem union_three (μ : Measure Y) [IsFiniteMeasure μ] (A B C E : Set Y) (α : ℝ)
    (h : E ⊆ (A ∪ B) ∪ C) (ha : μ.real A ≤ α/3)
    (hb : μ.real B ≤ α/3) (hc : μ.real C ≤ α/3) : μ.real E ≤ α := by
  have e := measureReal_mono (μ := μ) h
  linarith [measureReal_union_le (μ := μ) (A ∪ B) C,measureReal_union_le (μ := μ) A B]

theorem wrong_certification (μ : Measure Y) [IsFiniteMeasure μ]
    (t b : Y → ℝ) (I : Y → Set ℝ) (pos neg : Set Y) (k α : ℝ)
    (hp : ∀ y ∈ pos, ∀ z ∈ I y, k < t y-z)
    (hn : ∀ y ∈ neg, ∀ z ∈ I y, t y-z < k)
    (hc : μ.real {y | b y ∉ I y} ≤ α) :
    μ.real {y | (y ∈ pos ∧ t y-b y ≤ k) ∨ (y ∈ neg ∧ k ≤ t y-b y)} ≤ α := by
  apply le_trans _ hc
  refine measureReal_mono ?_
  intro y hy h
  rcases hy with ⟨e,f⟩|⟨e,f⟩
  · exact (not_lt.mpr f) (hp y e _ h)
  · exact (not_lt.mpr f) (hn y e _ h)

omit [MeasurableSpace Y] in
theorem diameter_event (C : Y → Set ℝ) (b c w : Y → ℝ) (d : ℝ)
    (hw : ∀ y, ∀ x ∈ C y, ∀ z ∈ C y, z-x ≤ w y) (hg : ∀ y, d ≤ c y-b y) :
    {y | b y ∈ C y} ∩ {y | c y ∈ C y} ⊆ {y | d ≤ w y} :=
  fun y hy => (hg y).trans (hw y _ hy.1 _ hy.2)

theorem common_mass (ν μ : Measure Y) [IsFiniteMeasure ν] (A B D G : Set Y)
    (α : ℝ) (ha : ν.real Aᶜ ≤ α) (hb : ν.real Bᶜ ≤ α)
    (hs : G ∩ (A ∩ B) ⊆ D) (hd : ν.real D ≤ μ.real D) :
    max 0 (ν.real G-2*α) ≤ μ.real D := by
  have sub : G ⊆ D ∪ (Aᶜ ∪ Bᶜ) := by
    intro y hy
    by_cases h : y ∈ A
    · by_cases k : y ∈ B
      · exact Or.inl (hs ⟨hy,h,k⟩)
      · exact Or.inr (Or.inr k)
    · exact Or.inr (Or.inl h)
  apply max_le measureReal_nonneg
  linarith [measureReal_mono (μ := ν) sub,measureReal_union_le (μ := ν) D (Aᶜ ∪ Bᶜ),
    measureReal_union_le (μ := ν) Aᶜ Bᶜ]

theorem sharp_intersection (P : Measure Y) [IsFiniteMeasure P] (A B D : Set Y)
    (α β : ℝ) (ha : P.real Aᶜ ≤ α) (hb : β ≤ P.real B) (h : A ∩ B ⊆ D) :
    max 0 (β-α) ≤ P.real D := by
  have sub : B ⊆ D ∪ Aᶜ := by
    intro y hy
    by_cases k : y ∈ A
    · exact Or.inl (h ⟨k,hy⟩)
    · exact Or.inr k
  apply max_le measureReal_nonneg
  linarith [measureReal_mono (μ := P) sub,measureReal_union_le (μ := P) D Aᶜ]

theorem np_order (μ : Measure Y) (p q u v : Y → ℝ) (k : ℝ) (hk : 0 < k)
    (hu : ∀ y, u y ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ y, (q y ≤ k*p y ∧ v y = 0) ∨ (k*p y ≤ q y ∧ v y = 1))
    (hq : Integrable (fun y => q y*(u y-v y)) μ)
    (hp : Integrable (fun y => p y*(u y-v y)) μ)
    (h : 0 ≤ ∫ y, q y*(u y-v y) ∂μ) :
    0 ≤ ∫ y, p y*(u y-v y) ∂μ := by
  have pt : ∀ y, q y*(u y-v y) ≤ k*(p y*(u y-v y)) := by
    intro y
    rw [← mul_assoc]
    rcases hv y with ⟨a,b⟩|⟨a,b⟩
    · rw [b,sub_zero]; exact mul_le_mul_of_nonneg_right a (hu y).1
    · rw [b]; exact mul_le_mul_of_nonpos_right a (sub_nonpos.mpr (hu y).2)
  have e := integral_mono hq (hp.const_mul k) pt
  rw [integral_const_mul] at e
  exact nonneg_of_mul_nonneg_right (h.trans e) hk

theorem gaussian_np_cut (κ z x : ℝ) (hκ : 0 ≤ κ) :
    let k := Real.exp (κ*(κ-z)-κ^2/2)
    let p := Real.exp (-(x^2)/2)
    let q := Real.exp (-((x-κ)^2)/2)
    (q ≤ k*p ∧ (if κ-z ≤ x then (1:ℝ) else 0) = 0) ∨
    (k*p ≤ q ∧ (if κ-z ≤ x then (1:ℝ) else 0) = 1) := by
  dsimp only
  rw [← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  split
  · rename_i h; right; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left h hκ],rfl⟩
  · rename_i h; left; exact ⟨by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hκ],rfl⟩

theorem critical_regions (κ z x : ℝ) (h : κ ≤ 2*z) :
    (x ≤ z ∨ κ-z ≤ x) ∧ ((x ≤ z ∧ κ-z ≤ x) ↔ x ∈ Set.Icc (κ-z) z) := by
  exact ⟨by by_cases k : x ≤ z; exact Or.inl k; right; linarith,
    ⟨fun k => ⟨k.2,k.1⟩, fun k => ⟨k.2,k.1⟩⟩⟩

theorem np_attainment (μ : Measure Y) [IsProbabilityMeasure μ] (A B : Set Y)
    (α β : ℝ) (hb : MeasurableSet B) (h : A ∪ B = Set.univ)
    (ha : μ.real A = 1-α) (he : μ.real B = β) :
    μ.real (A ∩ B) = max 0 (β-α) := by
  have e := measureReal_union_add_inter (μ := μ) (s := A) hb
  rw [h,ha,he] at e
  have hu : μ.real Set.univ = 1 := by simp [Measure.real]
  have eq : μ.real (A ∩ B) = β-α := by linarith
  exact eq.trans (max_eq_right (eq ▸ (measureReal_nonneg (μ := μ) (s := A ∩ B)))).symm

theorem expected_width (μ : Measure Y) [IsFiniteMeasure μ] (w : Y → ℝ) (A : Set Y) (d q : ℝ)
    (hd : 0 ≤ d) (hn : ∀ y, 0 ≤ w y) (hw : ∀ y ∈ A, d ≤ w y)
    (hi : Integrable w μ)
    (hq : q ≤ μ.real A) : d*q ≤ ∫ y, w y ∂μ := by
  have hs : A ⊆ {y | d ≤ w y} := fun y hy => hw y hy
  exact le_trans (mul_le_mul_of_nonneg_left (hq.trans (measureReal_mono hs)) hd)
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hn) hi d)

end BeyondFit
