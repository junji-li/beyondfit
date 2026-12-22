import BeyondFit.Midpoint
namespace BeyondFit
open MeasureTheory Set

theorem move_interval (x y t : ℝ) (h : x ≤ y) (ht : 0 ≤ t) (hx : -t/2 ≤ x) :
    Phi (y+t)-Phi (x+t) ≤ Phi y-Phi x := by
  have e := compare_normal (-t) 0 0 (Ioc x y) measurableSet_Ioc (by
    intro z hz
    have a : -t/2 ≤ z := hx.trans hz.1.le
    nlinarith [mul_le_mul_of_nonneg_right a ht])
  rw [Real.exp_zero,one_mul,normal_interval _ _ _ h,normal_interval _ _ _ h,sub_zero,sub_zero,
    sub_neg_eq_add,sub_neg_eq_add] at e
  exact e

theorem normal_unimodal (a u v : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (h : u ≤ v) :
    Phi (v+a)-Phi (v-a) ≤ Phi (u+a)-Phi (u-a) := by
  rcases le_total (2*a) (u+v) with k|k
  · have e := move_interval (u-a) (u+a) (v-u) (by linarith) (by linarith) (by linarith)
    rwa [show u-a+(v-u)=v-a by ring,show u+a+(v-u)=v+a by ring] at e
  · have e := move_interval (u-a) (v-a) (2*a) (by linarith) (by linarith) (by linarith)
    rw [show u-a+2*a=u+a by ring,show v-a+2*a=v+a by ring] at e
    linarith

theorem psi_abs (s a u : ℝ) : psi s a u = Phi (|u|/s+a/s)-Phi (|u|/s-a/s) := by
  unfold psi
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h,show (a-u)/s = -(u/s-a/s) by ring,
        show (-a-u)/s = -(u/s+a/s) by ring,Phi_symm,Phi_symm];ring
  · rw [abs_of_nonpos h,show (a-u)/s = -u/s+a/s by ring,show (-a-u)/s = -u/s-a/s by ring]

theorem psi_lower (s a b u v : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hb : a ≤ b)
    (hu : |u| ≤ v) : psi s a v ≤ psi s b u := by
  apply le_trans (b:=psi s a u)
  · rw [psi_abs,psi_abs,abs_of_nonneg ((abs_nonneg u).trans hu)]
    exact normal_unimodal _ _ _ (by positivity) (by positivity) (by gcongr)
  · unfold psi
    exact sub_le_sub (Phi_mono (by gcongr)) (Phi_mono (by gcongr))

theorem psi_range (s a u : ℝ) (hs : 0 < s) (ha : 0 ≤ a) : psi s a u ∈ Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (Phi_mono (by gcongr;linarith)),?_⟩
  unfold psi
  exact (sub_le_self _ (show 0 ≤ Phi _ from measureReal_nonneg)).trans measureReal_le_one

theorem psi_pos (s a u : ℝ) (hs : 0 < s) (ha : 0 < a) : 0 < psi s a u := by
  have h : (-a-u)/s < (a-u)/s := by gcongr;linarith
  have k := gaussian_positive 0 _ _ h
  rw [normal_interval _ _ _ h.le,sub_zero,sub_zero] at k
  exact k

end BeyondFit
