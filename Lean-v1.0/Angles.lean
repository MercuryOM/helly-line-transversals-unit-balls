import Distance
import Formula
import Mathlib.Geometry.Euclidean.Triangle
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open InnerProductGeometry Real
set_option maxHeartbeats 900000
theorem angle_sum {x y z : E} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hy : y ≠ 0) (e : b • y = a • x + c • z) :
    angle x y + angle y z = angle x z := by
  have k := angle_add_angle_sub_add_angle_sub_eq_pi (a • x) (smul_ne_zero hb.ne' hy)
  rw [show a • x - b • y = -(c • z) by rw [e]; abel,
      show b • y - a • x = c • z by rw [e]; abel,
      angle_neg_right,angle_smul_left_of_pos _ _ ha,angle_smul_right_of_pos _ _ hb,
      angle_smul_left_of_pos _ _ ha,angle_smul_right_of_pos _ _ hc,
      angle_smul_left_of_pos _ _ hb,angle_smul_right_of_pos _ _ hc] at k
  linarith

def Arc (a b c d : E) : Prop :=
  ‖a‖ = 1/2 ∧ ‖b‖ = 1/2 ∧ ‖c‖ = 1/2 ∧ ‖d‖ = 1/2 ∧
  angle (-b) c < π ∧
  angle a (-b) + angle (-b) c = angle a c ∧
  angle (-b) c + angle c (-d) = angle (-b) (-d) ∧
  angle a (-b) + angle (-b) (-d) = angle a (-d)

private theorem chord {a b : E} (ha : ‖a‖ = 1/2) (hb : ‖b‖ = 1/2)
    {t : ℝ} (h : angle a b = 2*t) :
    ‖a+b‖^2 = cos t ^ 2 ∧ ‖a-b‖^2 = sin t ^ 2 := by
  have k := cos_angle_mul_norm_mul_norm a b
  rw [ha,hb,h,cos_two_mul] at k
  rw [norm_add_sq_real,norm_sub_sq_real,ha,hb,sin_sq]; constructor <;> linarith

private theorem half {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ π/2) :
    Cert.UnitPair (sin t) (cos t) :=
  ⟨sin_nonneg_of_nonneg_of_le_pi lo (by linarith [pi_pos]),
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hi⟩,sin_sq_add_cos_sq t⟩

abbrev G (a b : E) := gap (1/2) a b
structure Row (L : Axis E) (a b c d : E) : Prop where
  ab : L.Pair (1/2) a b
  bc : L.Pair (1/2) b c
  cd : L.Pair (1/2) c d
  ac : L.Pair (1/2) a c
  bd : L.Pair (1/2) b d
  ad : L.Pair (1/2) a d

variable {a b c d : E} {L : Axis E}
theorem nonnegG (h : L.Pair (1/2) a b) : 0 ≤ G a b := gap_nonneg (by norm_num) h.2.2.1

theorem frame_of_arc (h : Row L a b c d) (arc : Arc (L.w a) (L.w b) (L.w c) (L.w d)) :
    Nonempty (Frame (G a b) (G b c) (G c d) (G a c) (G b d) (G a d)) := by
  obtain ⟨ha,hb,hc,hd,m,e₁,e₂,e₃⟩ := arc
  let A := angle (L.w a) (-L.w b)/2
  let B := angle (-L.w b) (L.w c)/2
  let C := angle (L.w c) (-L.w d)/2
  have ap : 0 ≤ A := div_nonneg (angle_nonneg _ _) (by norm_num)
  have bp : 0 ≤ B := div_nonneg (angle_nonneg _ _) (by norm_num)
  have cp : 0 ≤ C := div_nonneg (angle_nonneg _ _) (by norm_num)
  have lim : A+(B+C) ≤ π/2 := by
    unfold A B C; linarith [angle_le_pi (L.w a) (-L.w d)]
  have nb : ‖-L.w b‖ = 1/2 := by rw [norm_neg,hb]
  have nd : ‖-L.w d‖ = 1/2 := by rw [norm_neg,hd]
  have k₁ := (chord ha nb (t := A) (by unfold A; ring)).1
  have k₂ := (chord nb hc (t := B) (by unfold B; ring)).1
  have k₃ := (chord hc nd (t := C) (by unfold C; ring)).1
  have k₄ := (chord ha hc (t := A+B) (by unfold A B; linarith)).2
  have k₅ := (chord nb nd (t := B+C) (by unfold B C; linarith)).2
  have k₆ := (chord ha nd (t := A+(B+C)) (by unfold A B C; linarith)).1
  rw [show -L.w b + L.w c = -(L.w b-L.w c) by abel,norm_neg] at k₂
  rw [show -L.w b - -L.w d = -(L.w b-L.w d) by abel,norm_neg] at k₅
  rw [← sub_eq_add_neg] at k₁ k₃ k₆
  refine ⟨⟨L.t b-L.t a,L.t c-L.t b,L.t d-L.t c,sin A,cos A,sin B,cos B,sin C,cos C,
    sin (B+C),cos (B+C),sub_pos.mpr h.ab.2.2.2,sub_pos.mpr h.bc.2.2.2,sub_pos.mpr h.cd.2.2.2,
    half ap (by linarith),half bp (by linarith),half cp (by linarith),half (by linarith) (by linarith),
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by unfold B; linarith⟩,sin_add _ _,cos_add _ _,?_,?_,
    ?_,?_,?_,?_,?_,?_,nonnegG h.ab,nonnegG h.bc,nonnegG h.cd,nonnegG h.ac,nonnegG h.bd⟩⟩
  · rw [mul_comm (cos _),mul_comm (sin _),← cos_add]; exact (half (by linarith) lim).snd
  · rw [← cos_add]; exact (half (by linarith) (by linarith)).snd
  · unfold G gap; rw [L.split,k₁,cos_sq']; ring
  · unfold G gap; rw [L.split,k₂,cos_sq']; ring
  · unfold G gap; rw [L.split,k₃,cos_sq']; ring
  · unfold G gap; rw [L.split,k₄,sin_sq,cos_add]; ring
  · unfold G gap; rw [L.split,k₅,sin_sq]; ring
  · unfold G gap; rw [L.split,k₆,cos_sq',sin_add A]; ring
end FourBalls
