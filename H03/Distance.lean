import Base
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gap (r : ℝ) (a b : E) := dist a b ^ 2 - (2*r)^2
omit [InnerProductSpace ℝ E] in
theorem gap_nonneg {r : ℝ} {a b : E} (hr : 0 < r) (h : 2*r ≤ dist a b) :
    0 ≤ gap r a b := sub_nonneg.mpr ((sq_le_sq₀ (by positivity) dist_nonneg).mpr h)

namespace Axis
variable {L : Axis E} {r : ℝ} {a b c d : E}
def Pair (L : Axis E) (r : ℝ) (a b : E) :=
  L.Hit r a ∧ L.Hit r b ∧ 2*r ≤ dist a b ∧ L.t a < L.t b

theorem Hit.sq (h : L.Hit r a) : ‖L.w a‖^2 ≤ r^2 :=
  (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h

theorem Pair.cost (h : L.Pair r a b) :
    ‖L.w a + L.w b‖^2 + 2*(r^2 - ‖L.w a‖^2) + 2*(r^2 - ‖L.w b‖^2) ≤
      (L.t b - L.t a)^2 := by
  have hr := (norm_nonneg _).trans h.1
  have H := (sq_le_sq₀ (by linarith : 0 ≤ 2*r) dist_nonneg).mpr h.2.2.1
  rw [split L, norm_sub_sq_real] at H
  rw [norm_add_sq_real]
  linarith

theorem Pair.bound (h : L.Pair r a b) : ‖L.w a + L.w b‖ ≤ L.t b - L.t a := by
  apply (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr h.2.2.2.le)).mp
  linarith [h.cost,h.1.sq,h.2.1.sq]

theorem Pair.sat (h : L.Pair r a b) (e : ‖L.w a + L.w b‖ = L.t b - L.t a) :
    ‖L.w a‖^2 = r^2 ∧ ‖L.w b‖^2 = r^2 := by
  have k := h.cost
  rw [e] at k
  constructor <;> linarith [h.1.sq,h.2.1.sq]

theorem strict_cross (h : L.Pair r a b) (j : L.Pair r b c) :
    -⟪L.w a + L.w b, L.w b + L.w c⟫ < (L.t b - L.t a)*(L.t c - L.t b) := by
  have hx := sub_pos.mpr h.2.2.2
  have hy := sub_pos.mpr j.2.2.2
  have k := neg_le_abs ⟪L.w a + L.w b, L.w b + L.w c⟫ |>.trans (abs_real_inner_le_norm _ _)
  rcases h.bound.lt_or_eq with l|l
  · exact lt_of_le_of_lt k (lt_of_le_of_lt (mul_le_mul_of_nonneg_left j.bound (norm_nonneg _))
      (mul_lt_mul_of_pos_right l hy))
  rcases j.bound.lt_or_eq with m|m
  · rw [l] at k; exact lt_of_le_of_lt k (mul_lt_mul_of_pos_left m hx)
  have hs := h.sat l
  have js := j.sat m
  let u := L.w a + L.w b
  let v := L.w b + L.w c
  let x := L.t b - L.t a
  let y := L.t c - L.t b
  have left : 2*⟪u,L.w b⟫ = x^2 := by
    change _ = (L.t b - L.t a)^2
    rw [← l, norm_add_sq_real]; unfold u
    rw [inner_add_left,real_inner_self_eq_norm_sq]; linarith [hs.1,hs.2]
  have right : 2*⟪v,L.w b⟫ = y^2 := by
    change _ = (L.t c - L.t b)^2
    rw [← m, norm_add_sq_real]; unfold v
    rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_comm (L.w c)]
    linarith [js.1,js.2]
  have ne : y • u + x • v ≠ 0 := by
    intro e
    have eq := congrArg (fun z => ⟪z,L.w b⟫) e
    simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at eq
    have lp : 0 < ⟪u,L.w b⟫ := by linarith [sq_pos_of_pos (show 0 < x from hx)]
    have rp : 0 < ⟪v,L.w b⟫ := by linarith [sq_pos_of_pos (show 0 < y from hy)]
    exact (add_pos (mul_pos hy lp) (mul_pos hx rp)).ne' eq
  have pos := sq_pos_of_pos (norm_pos_iff.mpr ne)
  change ‖u‖ = x at l
  change ‖v‖ = y at m
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,l,m] at pos
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  change x*y*(-⟪u,v⟫) < x*y*(x*y)
  linarith

theorem acute (h : L.Pair r a b) (j : L.Pair r b c) :
    ‖L.w a - L.w c‖ < L.t c - L.t a := by
  apply (sq_lt_sq₀ (norm_nonneg _) (sub_pos.mpr (h.2.2.2.trans j.2.2.2)).le).mp
  rw [show L.w a - L.w c = (L.w a + L.w b) - (L.w b + L.w c) by abel, norm_sub_sq_real]
  linarith [h.cost,j.cost,h.1.sq,h.2.1.sq,j.2.1.sq,strict_cross h j]


theorem gap_eq (L : Axis E) (r : ℝ) (a b : E) :
    gap r a b = (L.t b - L.t a)^2 - ‖L.w a + L.w b‖^2 -
      2*(r^2 - ‖L.w a‖^2) - 2*(r^2 - ‖L.w b‖^2) := by
  unfold gap
  rw [split L, norm_sub_sq_real,norm_add_sq_real]
  ring

theorem distance (h : L.Pair r a b) (j : L.Pair r b c) (k : L.Pair r c d) :
    gap r a b + gap r b c + gap r c d < gap r a d := by
  have cross := (real_inner_le_norm (L.w a + L.w b) (L.w c + L.w d)).trans
    (mul_le_mul h.bound k.bound (norm_nonneg _) (sub_pos.mpr h.2.2.2).le)
  rw [gap_eq L,gap_eq L r b,gap_eq L r c,gap_eq L r a d,
    show L.w a + L.w d = ((L.w a + L.w b) - (L.w b + L.w c)) + (L.w c + L.w d) by abel,
    norm_add_sq_real (_ - _),norm_sub_sq_real,inner_sub_left]
  linarith [strict_cross h j,strict_cross j k,h.2.1.sq,k.1.sq]

theorem transverse (ha : L.Hit r a) (hb : L.Hit r b) : ‖L.w a - L.w b‖ ≤ 2*r :=
  (norm_sub_le _ _).trans ((add_le_add ha hb).trans (two_mul r).ge)

theorem split_inner (L : Axis E) (a b c : E) :
    ⟪b-a,c-a⟫ = (L.t b-L.t a)*(L.t c-L.t a) + ⟪L.w b-L.w a,L.w c-L.w a⟫ := by
  have eq (p : E) : p-a = (L.w p-L.w a) + (L.t p-L.t a) • L.v := by unfold w atT; module
  rw [eq b,eq c,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_comm L.v (L.w b - L.w a),
    inner_sub_right L.v,inner_sub_right L.v,perp,perp,perp,real_inner_self_eq_norm_sq,L.unit]
  ring
end Axis
end FourBalls
