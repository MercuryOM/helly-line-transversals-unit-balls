import Bend
noncomputable section
namespace HB
open Real Set
set_option maxHeartbeats 1500000

theorem angle_step (D T R θ K : ℝ) (hd : 0 < D) (ht : T ≠ 0)
    (hr : 0 < R) (he : R^2 = D^2+T^2) (lo : 0 < θ) (hi : θ < π/2)
    (order : 0 < T*(cos θ*T+sin θ*D))
    (lim : cos θ*D-sin θ*T ≤ K) :
    -θ*T ≤ (arcsin (K/R)-arcsin (D/R))*|T| := by
  let α := arcsin (D/R)
  have al : 0 ≤ α := arcsin_nonneg.mpr (div_pos hd hr).le
  have d : D/R < 1 := (div_lt_one hr).mpr (by nlinarith [sq_pos_of_ne_zero ht])
  have ah : α < π/2 := arcsin_lt_pi_div_two.mpr d
  have s : sin α = D/R := sin_arcsin (by linarith [div_pos hd hr]) d.le
  have c : cos α = |T|/R := by
    unfold α
    rw [cos_arcsin,show 1-(D/R)^2 = T^2/R^2 by field_simp; linarith,
      Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,Real.sqrt_sq hr.le]
  rcases ht.lt_or_gt with neg|pos
  · rw [abs_of_neg neg] at c ⊢
    have h : α+θ ≤ π/2 := by
      by_contra! hh
      have e := Real.cos_nonpos_of_pi_div_two_le_of_le hh.le (by linarith : α+θ ≤ π+π/2)
      rw [cos_add,c,s] at e
      field_simp at e
      have := neg_of_mul_pos_right order neg.le
      linarith
    have k : α+θ ≤ arcsin (K/R) := by
      rw [← arcsin_sin (by linarith : -(π/2) ≤ α+θ) h]
      apply arcsin_le_arcsin
      rw [sin_add,c,s]
      field_simp
      linarith
    change -θ*T ≤ (arcsin (K/R)-α)* -T
    nlinarith
  · rw [abs_of_pos pos] at c ⊢
    have k : α-θ ≤ arcsin (K/R) := by
      rw [← arcsin_sin (by linarith : -(π/2) ≤ α-θ) (by linarith)]
      apply arcsin_le_arcsin
      rw [sin_sub,c,s]
      field_simp
      linarith
    change -θ*T ≤ (arcsin (K/R)-α)*T
    nlinarith

theorem two_slices (a b u v P L T θ X Y : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ P)
    (hu : X^2 ≤ a^2+2*u-P) (hv : Y^2 ≤ b^2+2*v-P)
    (zero : P = 0 → u = 0 ∧ v = 0)
    (cs : (u+v)^2 ≤ L*P) (gap : (a-b)^2+L < T^2) (ht : T ≠ 0)
    (lo : 0 < θ) (hi : θ < π/2) (order : 0 < T*(cos θ*T+sin θ*(a+b)))
    (lim : cos θ*(a+b)-sin θ*T = X+Y) :
    0 < θ*T + (u/a+v/b) := by
  rcases hp.eq_or_lt with eq|pos
  · obtain ⟨rfl,rfl⟩ := zero eq.symm
    subst P
    have hx : X+Y ≤ a+b := by
      exact add_le_add (le_trans (le_abs_self X) ((sq_le_sq₀ (abs_nonneg X) ha.le).mp (by rw [sq_abs]; linarith))) (le_trans (le_abs_self Y) ((sq_le_sq₀ (abs_nonneg Y) hb.le).mp (by rw [sq_abs]; linarith)))
    have si := sin_pos_of_pos_of_lt_pi lo (by linarith)
    have co := cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hi⟩)
    have ne : 0 < T := by
      by_contra! bad
      have k := neg_of_mul_pos_right order bad
      have f := mul_neg_of_pos_of_neg si k
      have g := mul_le_mul_of_nonneg_left hx co.le
      nlinarith only [f,g,congrArg (fun x => cos θ*x) lim,
        congrArg (fun x => x*(a+b)) (sin_sq_add_cos_sq θ),
        mul_le_mul_of_nonneg_right (cos_le_one θ) (add_pos ha hb).le]
    simpa using mul_pos lo ne
  let R := √((a+b)^2+T^2)
  have hr : 0 < R := by unfold R; positivity
  have he : R^2 = (a+b)^2+T^2 := Real.sq_sqrt (by positivity)
  have H := angle_support a b u v P L R ha hb pos ((sq_nonneg _).trans hu) ((sq_nonneg _).trans hv) hr cs (by linarith)
  rw [he,add_sub_cancel_left,Real.sqrt_sq_eq_abs,lt_div_iff₀ (abs_pos.mpr ht)] at H
  have k := angle_step _ _ _ θ (rad a u P 1+rad b v P 1) (add_pos ha hb) ht hr he lo hi order (by
    rw [lim]
    unfold rad
    simp only [one_pow,mul_one]
    exact add_le_add (Real.le_sqrt_of_sq_le hu) (Real.le_sqrt_of_sq_le hv))
  linarith
#print axioms two_slices


