import AngleBound
import Motion
noncomputable section
open scoped RealInnerProductSpace
open Real FourBalls
namespace HB
set_option maxHeartbeats 1400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Frame (L M : Axis E) where
  θ : ℝ
  lo : 0 < θ
  hi : θ < π/2
  e : E
  ort : ⟪L.v,e⟫ = 0
  unit : ‖e‖ = 1
  rot : M.v = cos θ • L.v + sin θ • e

variable {L M : Axis E}
theorem frameOf (h : 0 < ⟪L.v,M.v⟫) (ne : L.v ≠ M.v) : Nonempty (Frame L M) := by
  let θ := arccos ⟪L.v,M.v⟫
  have lt : ⟪L.v,M.v⟫ < 1 := by
    have e := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    rw [norm_sub_sq_real,L.unit,M.unit] at e
    linarith
  have lo : 0 < θ := arccos_pos.mpr lt
  have hi : θ < π/2 := arccos_lt_pi_div_two.mpr h
  have cc : cos θ = ⟪L.v,M.v⟫ := cos_arccos (by linarith) lt.le
  have ss := sin_pos_of_pos_of_lt_pi lo (by linarith)
  refine ⟨θ,lo,hi,(sin θ)⁻¹ • (M.v-cos θ • L.v),?_,?_,?_⟩
  · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,L.unit,cc]
    ring
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ss)]
    rw [← div_eq_inv_mul,div_eq_one_iff_eq ss.ne']
    apply (sq_eq_sq₀ (norm_nonneg _) ss.le).mp
    rw [norm_sub_sq_real,M.unit,real_inner_smul_right,real_inner_comm,norm_smul,L.unit,
        Real.norm_eq_abs,mul_one,sq_abs,← cc]
    linarith [sin_sq_add_cos_sq θ]
  · rw [smul_inv_smul₀ ss.ne']; abel

namespace Frame
variable (F : Frame L M)
def x (z : E) := ⟪F.e,L.w z⟫
def y (z : E) := L.w z - F.x z • F.e
def f := cos F.θ • F.e - sin F.θ • L.v

def p := M.o-L.o - ⟪L.v,M.o-L.o⟫ • L.v - ⟪F.e,M.o-L.o⟫ • F.e
def X (z : E) := cos F.θ * F.x z - sin F.θ * L.t z - ⟪F.f,M.o-L.o⟫

theorem unitf : ‖F.f‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  unfold f
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm,F.ort,
      norm_smul,norm_smul,F.unit,L.unit,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,mul_one,sq_abs,sq_abs]
  linarith [sin_sq_add_cos_sq F.θ]

theorem orty (z : E) : ⟪F.e,F.y z⟫ = 0 ∧ ⟪L.v,F.y z⟫ = 0 := by
  unfold y x
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,F.unit,F.ort,L.perp]
  constructor <;> ring

theorem ortp : ⟪F.e,F.p⟫ = 0 ∧ ⟪L.v,F.p⟫ = 0 := by
  unfold p
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm L.v F.e,F.unit,L.unit,F.ort]
  constructor <;> ring

theorem proj (z w : E) : M.t z - M.t w =
    cos F.θ * (L.t z-L.t w)+sin F.θ * (F.x z-F.x w) := by
  rw [M.sub_t,F.rot,inner_add_left,real_inner_smul_left,real_inner_smul_left,L.sub_t]
  unfold x Axis.w Axis.atT
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_comm L.v F.e,F.ort]
  ring

theorem coord (z : E) : z - M.o = (F.y z-F.p) + (F.X z • F.f + M.t z • M.v) := by
  have h : M.t z = cos F.θ*(L.t z-⟪L.v,M.o-L.o⟫) + sin F.θ*(F.x z-⟪F.e,M.o-L.o⟫) := by
    unfold Axis.t x Axis.w Axis.atT
    rw [F.rot]
    simp only [Axis.t,inner_add_left,inner_sub_right,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm L.v F.e,F.ort]
    ring
  rw [h,F.rot]
  unfold X f y p Axis.w Axis.atT
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have k := sin_sq_add_cos_sq F.θ
  generalize F.x z = a
  generalize L.t z = b
  generalize ⟪L.v,M.o-L.o⟫ = c
  generalize ⟪F.e,M.o-L.o⟫ = d'
  linear_combination (norm := module)
    (congrArg (fun t : ℝ => t • ((c-b) • L.v+(d'-a) • F.e)) k)

theorem slice {r : ℝ} {z : E} (hz : ‖L.w z‖ = r) (hm : M.Hit r z) :
    (F.X z)^2 ≤ (F.x z)^2+2*⟪F.y z,F.p⟫-‖F.p‖^2 := by
  have m := hm.sq
  rw [Axis.w,Axis.atT,← sub_sub,F.coord,← add_assoc,add_sub_cancel_right,
      norm_add_sq_real,real_inner_smul_right,real_inner_comm,norm_smul,F.unitf,
      Real.norm_eq_abs,mul_one,sq_abs,norm_sub_sq_real] at m
  have o : ⟪F.f,F.y z-F.p⟫ = 0 := by
    unfold f
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      (F.orty z).1,(F.orty z).2,F.ortp.1,F.ortp.2]; ring
  rw [o] at m
  have k : r^2 = ‖F.y z‖^2+(F.x z)^2 := by
    rw [← hz,show L.w z = F.y z + F.x z • F.e by unfold y; abel,
      norm_add_sq_real,real_inner_smul_right,real_inner_comm,(F.orty z).1,norm_smul,F.unit,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  linarith

def cut (z : E) := -F.θ*L.t z - ⟪F.y z,F.p⟫/F.x z

theorem pair {r : ℝ} {z w : E} (hr : 0 < r) (hz : ‖L.w z‖ = r) (hw : ‖L.w w‖ = r)
    (mz : M.Hit r z) (mw : M.Hit r w) (sep : 2*r < dist z w)
    (ord : 0 < (L.t z-L.t w)*(M.t z-M.t w))
    (a : 0 < F.x z) (b : F.x w < 0) : F.cut z < F.cut w := by
  have cs := real_inner_mul_inner_self_le (F.y z+F.y w) F.p
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,inner_add_left,← sq] at cs
  have gap : (F.x z - -F.x w)^2+‖F.y z+F.y w‖^2 < (L.t z-L.t w)^2 := by
    have g : 0 < gap r z w := sub_pos.mpr ((sq_lt_sq₀ (by positivity) dist_nonneg).mpr sep)
    rw [L.gap_eq,hz,hw] at g
    have e : L.w z+L.w w = (F.y z+F.y w)+(F.x z+F.x w) • F.e := by unfold y; module
    rw [e,norm_add_sq_real,real_inner_smul_right,real_inner_comm,inner_add_right,(F.orty z).1,
      (F.orty w).1,norm_smul,F.unit,Real.norm_eq_abs,mul_one,sq_abs] at g
    linarith
  have t := left_ne_zero_of_mul (ne_of_gt ord)
  rw [F.proj] at ord
  have h := two_slices _ _ _ _ _ _ _ _ _ _ a (neg_pos.mpr b) (sq_nonneg _) (F.slice hz mz)
    (show (-F.X w)^2 ≤ (-F.x w)^2+2*⟪F.y w,F.p⟫-‖F.p‖^2 by rw [neg_sq,neg_sq]; exact F.slice hw mw)
    (fun e => by
      have k : F.p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp e)
      simp [k])
    cs gap t F.lo F.hi (by simpa only [sub_eq_add_neg] using ord) (by unfold X; ring)
  unfold cut
  rw [div_neg] at h
  linarith
#print axioms pair

