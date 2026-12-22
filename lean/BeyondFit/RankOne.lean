import BeyondFit.Base

/-! B.2, §4.1, C.3. The arguments a,l are the *observed* weight contrasts.
They are held fixed in every candidate image. -/
namespace BeyondFit

noncomputable def clip (x : ℝ) := max (-1) (min 1 x)
noncomputable def fit (D X γ : ℝ) := clip (D*X/(D^2+γ/2))
noncomputable def forecast (D X Q a l : ℝ) := a*Q+l*X-D*a*l
noncomputable def visible (m x q a l : ℝ) := (x-m*a)*(q-m*l)/m

theorem clip_bound (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_odd (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  rcases le_total x (-1) with h | h
  · rw [min_eq_left (by linarith : 1 ≤ -x), max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      min_eq_right (by linarith : x ≤ 1), max_eq_left h]; ring
  rcases le_total x 1 with h' | h'
  · rw [min_eq_right (by linarith : -x ≤ 1), max_eq_right (by linarith : -1 ≤ -x),
      min_eq_right h', max_eq_right h]
  · rw [min_eq_right (by linarith : -x ≤ 1), max_eq_left (by linarith : -x ≤ -1),
      min_eq_left h', max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]

theorem fit_odd (D X γ : ℝ) : fit D (-X) γ = -fit D X γ := by
  rw [fit, mul_neg, neg_div, clip_odd]; rfl

theorem clip_optimal (x z : ℝ) (hz : -1 ≤ z ∧ z ≤ 1) :
    0 ≤ (z-clip x)*(clip x-x) := by
  rcases le_total x (-1) with h | h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h)]
    exact mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr h)
  rcases le_total x 1 with h' | h'
  · rw [clip, min_eq_right h', max_eq_right h]; simp
  · rw [clip, min_eq_left h', max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2) (sub_nonpos.mpr h')

noncomputable def objective (D X γ z : ℝ) := (X-D*z)^2 + γ*(1+z^2)/2

theorem unique_fit (D X γ z : ℝ) (hγ : 0 < γ) (hz : -1 ≤ z ∧ z ≤ 1)
    (hne : z ≠ fit D X γ) : objective D X γ (fit D X γ) < objective D X γ z := by
  have hd : 0 < D^2+γ/2 := by positivity
  let u := D*X/(D^2+γ/2)
  have hu : u*(D^2+γ/2) = D*X := div_mul_cancel₀ _ hd.ne'
  have hp := mul_nonneg hd.le (clip_optimal u z hz)
  have hs := mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  change 0 < _ * (z - clip u)^2 at hs
  unfold objective
  change (X-D*clip u)^2 + γ*(1+(clip u)^2)/2 < _
  nlinarith only [hs, hp, congrArg (fun y : ℝ => (z-clip u)*y) hu]

theorem clip_scale (x : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ clip x = c*x := by
  by_cases h : 1 < x
  · have hx : 0 < x := by linarith
    refine ⟨1/x, by positivity, (div_le_iff₀ hx).mpr (by linarith), ?_⟩
    rw [clip, min_eq_left h.le, max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      div_mul_cancel₀ _ hx.ne']
  by_cases k : x < -1
  · have hx : 0 < -x := by linarith
    refine ⟨1/(-x), by positivity, (div_le_iff₀ hx).mpr (by linarith), ?_⟩
    rw [clip, max_eq_left ((min_le_right _ _).trans k.le), div_neg, neg_mul,
      div_mul_cancel₀ _ (by linarith : x ≠ 0)]
  exact ⟨1, one_pos, le_rfl, by rw [clip, min_eq_right (le_of_not_gt h),
    max_eq_right (le_of_not_gt k), one_mul]⟩

theorem shrinkage (D X γ : ℝ) (hd : D ≠ 0) (hg : 0 < γ) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ D*fit D X γ = k*X := by
  obtain ⟨c,hc,hc',he⟩ := clip_scale (D*X/(D^2+γ/2))
  have hp := sq_pos_of_ne_zero hd
  have hden : 0 < D^2+γ/2 := by positivity
  refine ⟨c*D^2/(D^2+γ/2), by positivity, (div_lt_iff₀ hden).mpr ?_, ?_⟩
  · nlinarith
  · rw [fit, he]; ring

theorem prediction_gap (m x q a l : ℝ) (hm : m ≠ 0) :
    visible m x q a l = x*q/m - forecast m x q a l := by
  unfold visible forecast
  field_simp
  ring

theorem did_bit (D X Q a l H t γ δ : ℝ) (hd : D ≠ 0) (hq : Q ≠ 0)
    (hg : 0 < γ) (hδ : 0 < δ) (ha : a = fit D X γ) (hl : l = fit D Q δ)
    (ht : t = H - forecast D X Q a l) :
    X = (if 0 < (H-t)*D*Q then |X| else -|X|) ∧
    t-visible D X Q a l = H-X*Q/D := by
  obtain ⟨u,hu,hu',eu⟩ := shrinkage D X γ hd hg
  obtain ⟨v,hv,hv',ev⟩ := shrinkage D Q δ hd hδ
  rw [← ha] at eu
  rw [← hl] at ev
  have hpos : 0 < Q^2 * (u+(1-u)*v) :=
    mul_pos (sq_pos_of_ne_zero hq) (add_pos hu (mul_pos (sub_pos.mpr hu') hv))
  have e : (H-t)*D*Q = X*(Q^2*(u+(1-u)*v)) := by
    rw [ht, forecast]
    linear_combination (Q^2-D*l*Q)*eu + (X*Q-u*X*Q)*ev
  constructor
  · simp only [e, mul_pos_iff_of_pos_right hpos]
    split
    · rename_i h; exact (abs_of_pos h).symm
    · rename_i h; rw [abs_of_nonpos (le_of_not_gt h), neg_neg]
  · rw [ht, prediction_gap _ _ _ _ _ hd]; ring

theorem reflected (D X Q a l m P q δ : ℝ) :
    forecast D (-X) Q (-a) l = -forecast D X Q a l ∧
    (-X-D*(-a))^2 = (X-D*a)^2 ∧ (1+(-a)^2)/2 = (1+a^2)/2 ∧
    visible m (-P) q (-a) l - δ = -(visible m P q a l + δ) := by
  unfold forecast visible
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem margin (D X Q a l H m x q δ k : ℝ) (hm : m ≠ 0) :
    H - forecast D X Q a l - (visible m x q a l + δ) - k =
    H-x*q/m+a*(q-Q)+l*(x-X)+a*l*(D-m)-δ-k := by
  rw [prediction_gap _ _ _ _ _ hm]; unfold forecast; ring

theorem same_image {Ω R : Type} (S : Set Ω) (m x q δ : Ω → ℝ) (a l : ℝ)
    (hm : ∀ i ∈ S, 0 < m i) (report : Set ℝ → R) :
    report ((fun i => visible (m i) (x i) (q i) a l + δ i) '' S) =
    report ((fun i => x i*q i/m i - forecast (m i) (x i) (q i) a l + δ i) '' S) := by
  apply congrArg report
  apply Set.image_congr
  intro i hi
  simp only [prediction_gap _ _ _ _ _ (hm i hi).ne']

end BeyondFit
