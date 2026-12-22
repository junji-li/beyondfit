import BeyondFit.RankOne

/-! §5 and C.3. Secants replace derivatives. A bound on the closed
relaxation is not an existence witness on a restricted domain. -/
namespace BeyondFit

noncomputable def curve (a b c m : ℝ) := b/m + a*m + c

theorem secant (a b c x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (curve a b c y - curve a b c x)*(x*y) = (y-x)*(a*(x*y)-b) := by
  unfold curve
  field_simp
  ring

/-- Either an endpoint or the positive stationary root is as good as m. -/
theorem corner_min (a b c L m U low : ℝ) (hL : 0 < L) (hl : L ≤ m) (hu : m ≤ U)
    (el : low ≤ curve a b c L) (eu : low ≤ curve a b c U)
    (rootTest : a ≠ 0 → L < √(b/a) → √(b/a) < U → low ≤ curve a b c (√(b/a))) :
    low ≤ curve a b c m := by
  by_contra! h
  have hm := hL.trans_le hl
  have hU := hm.trans_le hu
  have A := mul_neg_of_neg_of_pos (sub_neg.mpr (h.trans_le el)) (mul_pos hL hm)
  have B := mul_pos (sub_pos.mpr (h.trans_le eu)) (mul_pos hm hU)
  rw [secant _ _ _ _ _ hL hm] at A
  rw [secant _ _ _ _ _ hm hU] at B
  have ha : a*(L*m) < b := by
    by_contra! hh
    exact (not_le.mpr A) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh))
  have hb : b < a*(m*U) := by
    by_contra! hh
    exact (not_le.mpr B) (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hh))
  have ap : 0 < a := by
    by_contra! hh
    have lm : L*m ≤ m*U := by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hl.trans hu) hm.le
    exact (not_le.mpr (ha.trans hb)) (mul_le_mul_of_nonpos_left lm hh)
  have hl' : L^2 < b/a := (lt_div_iff₀ ap).mpr (by
    rw [mul_comm]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith) ap.le) ha)
  have hu' : b/a < U^2 := (div_lt_iff₀ ap).mpr (by
    rw [mul_comm]; exact lt_of_lt_of_le hb (mul_le_mul_of_nonneg_left (by nlinarith) ap.le))
  let s := √(b/a)
  have hs : s^2 = b/a := Real.sq_sqrt ((sq_nonneg L).trans hl'.le)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have sl : L < s := by nlinarith
  have su : s < U := by nlinarith
  have bs : a*s^2 = b := by rw [hs, mul_div_cancel₀ _ ap.ne']
  have bad := mul_neg_of_neg_of_pos (sub_neg.mpr (h.trans_le (rootTest ap.ne' sl su))) (mul_pos (hL.trans sl) hm)
  change (curve a b c m-curve a b c s)*(s*m) < 0 at bad
  rw [secant _ _ _ _ _ (hL.trans sl) hm, ← bs] at bad
  have good : 0 ≤ (m-s)^2 * (a*s) := mul_nonneg (sq_nonneg _) (mul_nonneg ap.le hp)
  nlinarith only [good,bad]

theorem corner_max (a b c L m U high : ℝ) (hL : 0 < L) (hl : L ≤ m) (hu : m ≤ U)
    (el : curve a b c L ≤ high) (eu : curve a b c U ≤ high)
    (r : a ≠ 0 → L < √(b/a) → √(b/a) < U → curve a b c (√(b/a)) ≤ high) :
    curve a b c m ≤ high := by
  have e : ∀ x, curve (-a) (-b) (-c) x = -curve a b c x := by intro x; unfold curve; ring
  apply neg_le_neg_iff.mp
  rw [← e]
  apply corner_min _ _ _ _ _ _ _ hL hl hu
  · rw [e]; exact neg_le_neg el
  · rw [e]; exact neg_le_neg eu
  · rw [neg_div, div_neg, neg_neg]
    intro ha lo hi
    rw [e]; exact neg_le_neg (r (neg_ne_zero.mp ha) lo hi)

theorem affine_bound (x L U a b lo hi : ℝ) (hx : x ∈ Set.Icc L U)
    (hl : a*L+b ∈ Set.Icc lo hi) (hu : a*U+b ∈ Set.Icc lo hi) :
    a*x+b ∈ Set.Icc lo hi := by
  obtain ⟨h,k⟩ := hx
  obtain ⟨p,q⟩ := hl
  obtain ⟨r,s⟩ := hu
  rcases le_total 0 a with ha | ha <;> constructor <;> nlinarith

theorem four_corners (m x q a l L U P Q lo hi : ℝ)
    (hx : x ∈ Set.Icc L U) (hq : q ∈ Set.Icc P Q)
    (h : ∀ y ∈ ({L,U} : Set ℝ), ∀ z ∈ ({P,Q} : Set ℝ), visible m y z a l ∈ Set.Icc lo hi) :
    visible m x q a l ∈ Set.Icc lo hi := by
  have e : ∀ y z, visible m y z a l = ((y-m*a)/m)*z + (-(y-m*a)*l*m/m) := by
    intro y z; unfold visible; ring
  have g : ∀ y ∈ ({L,U} : Set ℝ), visible m y q a l ∈ Set.Icc lo hi := by
    intro y hy
    rw [e]
    apply affine_bound _ _ _ _ _ _ _ hq
    · rw [← e]; exact h y hy P (by simp)
    · rw [← e]; exact h y hy Q (by simp)
  have f : ∀ y, visible m y q a l = ((q-m*l)/m)*y + (-(q-m*l)*a*m/m) := by
    intro y; unfold visible; ring
  rw [f]
  apply affine_bound _ _ _ _ _ _ _ hx
  · rw [← f]; exact g L (by simp)
  · rw [← f]; exact g U (by simp)

theorem curve_eq (m x q a l : ℝ) (hm : 0 < m) :
    visible m x q a l = curve (a*l) (x*q) (-a*q-l*x) m := by
  rw [prediction_gap _ _ _ _ _ hm.ne']; unfold curve forecast; ring

theorem contact_on_connected {Ω : Type} [TopologicalSpace Ω] (S : Set Ω)
    (f : Ω → ℝ) (k : ℝ) (x y : Ω) (hs : IsPreconnected S) (hf : ContinuousOn f S)
    (hx : x ∈ S) (hy : y ∈ S) (h : f x ≤ k) (h' : k ≤ f y) :
    ∃ z ∈ S, f z = k := hs.intermediate_value hx hy hf ⟨h,h'⟩

theorem threshold (t k K J H ρ δ : ℝ) (h : 0 < H) :
    (t-(K+ρ*H+J+δ) < k ↔ (t-k-K-J-δ)/H < ρ) ∧
    (t-(K+ρ*H+J+δ) = k ↔ ρ = (t-k-K-J-δ)/H) ∧
    (k < t-(K+ρ*H+J+δ) ↔ ρ < (t-k-K-J-δ)/H) := by
  rw [div_lt_iff₀ h, eq_div_iff h.ne', lt_div_iff₀ h]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro <;> linarith

theorem independent_departure (C k Γ : ℝ) (hg : 0 ≤ Γ) :
    ((∃ δ, |δ| ≤ Γ ∧ C-δ < k) ↔ C-Γ < k) ∧
    ((∀ δ, |δ| ≤ Γ → C-δ < k) ↔ C+Γ < k) ∧
    ((∃ δ, |δ| ≤ Γ ∧ k < C-δ) ↔ k < C+Γ) ∧
    ((∀ δ, |δ| ≤ Γ → k < C-δ) ↔ k < C-Γ) ∧
    ((∃ δ, |δ| ≤ Γ ∧ C-δ = k) ↔ |C-k| ≤ Γ) := by
  simp only [abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨δ,⟨_,h⟩,e⟩; linarith
  · exact fun h => ⟨Γ,⟨by linarith,le_rfl⟩,h⟩
  · intro h; linarith [h (-Γ) ⟨le_rfl,by linarith⟩]
  · rintro h δ ⟨p,_⟩; linarith
  · rintro ⟨δ,⟨h,_⟩,e⟩; linarith
  · exact fun h => ⟨-Γ,⟨le_rfl,by linarith⟩,by linarith⟩
  · exact fun h => h Γ ⟨by linarith,le_rfl⟩
  · rintro h δ ⟨_,p⟩; linarith
  · rintro ⟨δ,⟨a,b⟩,e⟩; constructor <;> linarith
  · exact fun h => ⟨C-k,h,by ring⟩

theorem unsigned_enclosure (t u B L U : ℝ) (h : B ∈ Set.Icc L U) :
    t-B ∈ Set.Icc (min t u - max |L| |U|) (max t u + max |L| |U|) := by
  obtain ⟨hl,hu⟩ := h
  constructor
  · linarith [min_le_left t u, le_abs_self U, le_max_right |L| |U|]
  · linarith [le_max_left t u, neg_le_abs L, le_max_left |L| |U|]

end BeyondFit
