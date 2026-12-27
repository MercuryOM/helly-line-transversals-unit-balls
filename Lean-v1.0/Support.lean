import Angles
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open InnerProductGeometry Real
set_option maxHeartbeats 1000000
def Pin (a b c : E) := ‖a‖ = 1/2 ∧ b = -a ∧ c = a
def Cases (a b c d : E) := Pin a b c ∨ Pin a b d ∨ Pin a c d ∨ Pin b c d ∨ Arc a b c d

def Active (a : E) (x : ℝ) := 0 ≤ x ∧ (0 < x → ‖a‖ = 1/2)
structure Balance (a b c d : E) (i j k l : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  w : ℝ
  ax : Active a x
  by' : Active b y
  cz : Active c z
  dw : Active d w
  sum : x+y+z+w=1
  eq : x • a + y • b + z • c + w • d = 0
  mom : (i*x) • a + (j*y) • b + (k*z) • c + (l*w) • d = 0

variable {a b c d : E} {i j k l x y z : ℝ}
omit [InnerProductSpace ℝ E] in
private theorem nz (h : ‖a‖ = 1/2) : a ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)

private theorem ray (ha : ‖a‖ = 1/2) (hb : ‖b‖ = 1/2)
    (hx : 0 < x) (hy : 0 < y) (eq : x • a = y • b) : a = b := by
  have e := congrArg norm eq
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos hy,ha,hb] at e
  rw [show y=x by linarith] at eq
  exact (smul_right_injective E hx.ne') eq

private theorem tri (hi : i < j) (hj : j < k) (ha : Active a x) (hb : Active b y)
    (hc : Active c z) (s : x+y+z=1) (e : x • a + y • b + z • c = 0)
    (m : (i*x) • a + (j*y) • b + (k*z) • c = 0) : Pin a b c := by
  have ac : ((j-i)*x) • a = ((k-j)*z) • c := by
    linear_combination (norm := module) j • e - m
  have ab : ((k-i)*x) • a = ((k-j)*y) • (-b) := by
    linear_combination (norm := module) k • e - m
  have xp : 0 < x := by
    by_contra! hn
    have ex : x = 0 := le_antisymm hn ha.1
    rw [ex,mul_zero,zero_smul] at ac ab
    rcases hb.1.eq_or_lt with ey|yp
    · have zp : 0 < z := by linarith
      exact smul_ne_zero (mul_pos (sub_pos.mpr hj) zp).ne' (nz (hc.2 zp)) ac.symm
    · exact smul_ne_zero (mul_pos (sub_pos.mpr hj) yp).ne' (neg_ne_zero.mpr (nz (hb.2 yp))) ab.symm
  have aa := ha.2 xp
  have xp₁ := mul_pos (sub_pos.mpr hi) xp
  have xp₂ := mul_pos (sub_pos.mpr (hi.trans hj)) xp
  have yp : 0 < y := hb.1.lt_of_ne (by
    intro eq; rw [← eq,mul_zero,zero_smul] at ab; exact smul_ne_zero xp₂.ne' (nz aa) ab)
  have zp : 0 < z := hc.1.lt_of_ne (by
    intro eq; rw [← eq,mul_zero,zero_smul] at ac; exact smul_ne_zero xp₁.ne' (nz aa) ac)
  exact ⟨aa,neg_eq_iff_eq_neg.mp (ray aa (by rw [norm_neg,hb.2 yp]) xp₂
    (mul_pos (sub_pos.mpr hj) yp) ab).symm,
    (ray aa (hc.2 zp) xp₁ (mul_pos (sub_pos.mpr hj) zp) ac).symm⟩


private theorem coincide (ha : ‖a‖ = 1/2) (hb : ‖b‖ = 1/2)
    (eq : angle a b = 0) : a = b := by
  obtain ⟨_,r,rp,e⟩ := angle_eq_zero_iff.mp eq
  exact (ray hb ha (show (0:ℝ) < 1 by norm_num) rp (by rw [one_smul,e])).symm

theorem classify (hi : i < j) (hj : j < k) (hk : k < l) (h : Balance a b c d i j k l) :
    Cases a b c d := by
  rcases h with ⟨x,y,z,w,ax,by',cz,dw,sum,e,m⟩
  rcases ax.1.eq_or_lt with hx|xp
  · subst x; simp only [zero_smul,mul_zero,zero_add] at e m sum
    exact Or.inr (Or.inr (Or.inr (Or.inl (tri hj hk by' cz dw sum e m))))
  rcases by'.1.eq_or_lt with hy|yp
  · subst y; simp only [zero_smul,mul_zero,add_zero] at e m sum
    exact Or.inr (Or.inr (Or.inl (tri (hi.trans hj) hk ax cz dw sum e m)))
  rcases cz.1.eq_or_lt with hz|zp
  · subst z; simp only [zero_smul,mul_zero,add_zero] at e m sum
    exact Or.inr (Or.inl (tri hi (hj.trans hk) ax by' dw sum e m))
  rcases dw.1.eq_or_lt with hw|wp
  · subst w; simp only [zero_smul,mul_zero,add_zero] at e m sum
    exact Or.inl (tri hi hj ax by' cz sum e m)
  have ha := ax.2 xp
  have hb := by'.2 yp
  have hc := cz.2 zp
  have hd := dw.2 wp
  have nb : ‖-b‖ = 1/2 := by rw [norm_neg,hb]
  have nd : ‖-d‖ = 1/2 := by rw [norm_neg,hd]
  have e₁ : angle a (-b) + angle (-b) c = angle a c := by
    apply angle_sum (mul_pos (sub_pos.mpr (hi.trans (hj.trans hk))) xp)
      (mul_pos (sub_pos.mpr (hj.trans hk)) yp) (mul_pos (sub_pos.mpr hk) zp) (nz nb)
    linear_combination (norm := module) m - l • e
  have e₂ : angle (-b) c + angle c (-d) = angle (-b) (-d) := by
    apply angle_sum (mul_pos (sub_pos.mpr hi) yp)
      (mul_pos (sub_pos.mpr (hi.trans hj)) zp) (mul_pos (sub_pos.mpr (hi.trans (hj.trans hk))) wp) (nz hc)
    linear_combination (norm := module) m - i • e
  have e₃ : angle a (-b) + angle (-b) (-d) = angle a (-d) := by
    apply angle_sum (mul_pos (sub_pos.mpr (hi.trans hj)) xp)
      (mul_pos (sub_pos.mpr hj) yp) (mul_pos (sub_pos.mpr hk) wp) (nz nb)
    linear_combination (norm := module) m - k • e
  rcases (angle_le_pi (-b) c).lt_or_eq with lt|eq
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hb,hc,hd,lt,e₁,e₂,e₃⟩)))
  have ab := coincide ha nb (by linarith [angle_le_pi a c,angle_nonneg a (-b)])
  have ad := coincide ha hd (by
    linarith [angle_neg_right a d,angle_le_pi a (-d),angle_nonneg a (-b),angle_nonneg c (-d)])
  exact Or.inr (Or.inl ⟨ha,neg_eq_iff_eq_neg.mp ab.symm,ad.symm⟩)

#print axioms classify
end FourBalls
