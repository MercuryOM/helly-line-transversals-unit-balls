import Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace HB
open Real Set
set_option maxHeartbeats 2000000

private theorem cauchy (m n z P L : ℝ) (hp : 0 < P) (hz : z^2 ≤ L*P) :
    (2*z-m*n)^2 ≤ (m^2+L)*(n^2+4*P) := by
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [sq_nonneg (2*P*m+z*n),mul_le_mul_of_nonneg_right hz (sq_nonneg n),
    mul_le_mul_of_nonneg_right hz hp.le]

private theorem bend (A B x y P L H : ℝ) (ha : 0 < A) (hb : 0 < B) (hp : 0 < P)
    (hz : (A*x+B*y)^2 ≤ L*P) (gap : (A-B)^2+L < H-(A+B)^2) :
    (A+B)*(x+y)^2 < (H-(A+B)^2)*((P+x^2)/A+(P+y^2)/B) := by
  have h := (cauchy (A-B) (x-y) _ _ _ hp hz).trans_lt
    (mul_lt_mul_of_pos_right gap (by positivity))
  rw [show 2*(A*x+B*y)-(A-B)*(x-y)=(A+B)*(x+y) by ring] at h
  have w : (x-y)^2+4*P ≤ (A+B)*((P+x^2)/A+(P+y^2)/B) := by
    field_simp
    nlinarith only [sq_nonneg (B*x+A*y), mul_nonneg hp.le (sq_nonneg (A-B))]
  have g : 0 ≤ L := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hz) hp
  apply lt_of_mul_lt_mul_left _ (add_nonneg ha.le hb.le)
  linarith only [h.trans_le (mul_le_mul_of_nonneg_left w (by nlinarith : 0 ≤ H-(A+B)^2))]

def rad (a u P t : ℝ) := √(a^2+2*u*t-P*t^2)
def rate (a u P t : ℝ) := (u-P*t)/rad a u P t
theorem rad_der (a u P t : ℝ) (h : 0 < a^2+2*u*t-P*t^2) :
    HasDerivAt (rad a u P) (rate a u P t) t ∧
    HasDerivAt (rate a u P) (-((P+(rate a u P t)^2)/rad a u P t)) t := by
  have hd : HasDerivAt (rad a u P) (rate a u P t) t := by
    have e := (((hasDerivAt_id' t).const_mul (2*u)).const_add (a^2) |>.sub
      (((hasDerivAt_id' t).pow 2).const_mul P)).sqrt h.ne'
    unfold rate rad
    convert e using 1
    dsimp
    ring
  refine ⟨hd,?_⟩
  have pos : 0 < rad a u P t := Real.sqrt_pos.mpr h
  convert (((hasDerivAt_id' t).const_mul P).const_sub u).div hd pos.ne' using 1
  · rfl
  unfold rate
  field_simp
  ring

private theorem ang_der {f g : ℝ → ℝ} {x R k : ℝ} (hr : 0 < R)
    (hx : 0 < f x) (hs : (f x)^2 < R^2)
    (df : HasDerivAt f (g x) x) (dg : HasDerivAt g (-k) x)
    (hk : f x * (g x)^2 < (R^2-(f x)^2)*k) :
    HasDerivAt (fun t => arcsin (f t / R)) (g x / √(R^2-(f x)^2)) x ∧
    ∃ z < 0, HasDerivAt (fun t => g t / √(R^2-(f t)^2)) z x := by
  have hp := sub_pos.mpr hs
  have ht : f x / R < 1 := (div_lt_one hr).mpr ((sq_lt_sq₀ hx.le hr.le).mp hs)
  have hl : -1 < f x / R := by linarith [div_pos hx hr]
  constructor
  · convert (Real.hasDerivAt_arcsin hl.ne' ht.ne).comp x (df.div_const R) using 1 <;> try rfl
    rw [show 1-(f x/R)^2 = (R^2-(f x)^2)/R^2 by field_simp,
      Real.sqrt_div hp.le,Real.sqrt_sq hr.le]
    field_simp
  · have d := ((df.pow 2).const_sub (R^2)).sqrt hp.ne'
    have pos := Real.sqrt_pos.mpr hp
    refine ⟨_,?_,dg.div d pos.ne'⟩
    dsimp
    apply div_neg_of_neg_of_pos _ (by positivity)
    field_simp
    nlinarith only [hk,congrArg (fun y : ℝ => k*y) (Real.sq_sqrt hp.le)]


private theorem positive_arc (a u P t : ℝ) (ha : 0 < a) (hp : 0 < P)
    (hu : 0 ≤ a^2+2*u-P) (ht : t ∈ Ico (0:ℝ) 1) :
    0 < a^2+2*u*t-P*t^2 := by
  nlinarith only [mul_pos (sub_pos.mpr ht.2) (sq_pos_of_pos ha),mul_nonneg ht.1 hu,
    mul_nonneg hp.le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2.le))]

theorem angle_support (a b u v P L R : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < P)
    (hu : 0 ≤ a^2+2*u-P) (hv : 0 ≤ b^2+2*v-P) (hr : 0 < R)
    (cs : (u+v)^2 ≤ L*P) (gap : (a-b)^2+L < R^2-(a+b)^2) :
    arcsin ((rad a u P 1 + rad b v P 1)/R) - arcsin ((a+b)/R) <
      (u/a+v/b)/√(R^2-(a+b)^2) := by
  let f := fun t => rad a u P t + rad b v P t
  let g := fun t => rate a u P t + rate b v P t
  let F := fun t => arcsin (f t/R)
  let G := fun t => g t/√(R^2-(f t)^2)
  have main (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivAt F (G t) t ∧ ∃ z < 0, HasDerivAt G z t := by
    have h := positive_arc a u P t ha hp hu ht
    have i := positive_arc b v P t hb hp hv ht
    have A : 0 < rad a u P t := Real.sqrt_pos.mpr h
    have B : 0 < rad b v P t := Real.sqrt_pos.mpr i
    have e : (rad a u P t-rad b v P t)^2+(L-4*(u+v)*t+4*P*t^2) < R^2-(f t)^2 := by
      unfold f
      linarith only [gap,show (rad a u P t)^2 = _ from Real.sq_sqrt h.le,
        show (rad b v P t)^2 = _ from Real.sq_sqrt i.le]
    have c : (rad a u P t * rate a u P t + rad b v P t * rate b v P t)^2 ≤
        (L-4*(u+v)*t+4*P*t^2)*P := by
      unfold rate
      rw [mul_div_cancel₀ _ A.ne',mul_div_cancel₀ _ B.ne']
      linarith only [cs]
    have l := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans c) hp
    obtain ⟨ha₁,ha₂⟩ := rad_der a u P t h
    obtain ⟨hb₁,hb₂⟩ := rad_der b v P t i
    apply ang_der (f := f) (g := g) hr (add_pos A B) (by nlinarith only [e,l,sq_nonneg (rad a u P t-rad b v P t)]) (ha₁.add hb₁)
      _ (bend _ _ _ _ _ _ _ A B hp c e)
    rw [neg_add]
    exact ha₂.add hb₂
  have anti : StrictAntiOn G (Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun t ht => (main t ht).2.choose_spec.2.continuousAt.continuousWithinAt)
    intro t ht
    obtain ⟨z,hz,dz⟩ := (main t (interior_subset ht)).2
    rwa [dz.deriv]
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one
    (by unfold F f rad; fun_prop) (fun x hx => (main x ⟨hx.1.le,hx.2⟩).1)
  have l := anti (left_mem_Ico.mpr zero_lt_one) ⟨ht.1.le,ht.2⟩ ht.1
  rw [eq] at l
  simpa [F,G,f,g,rate,rad,Real.sqrt_sq ha.le,Real.sqrt_sq hb.le] using l

