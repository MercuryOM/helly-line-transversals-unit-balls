import Improve
import Layout
import Scalar
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

variable (B : Axes m E) {δ ε : ℝ}

theorem separated (δ : ℝ) (he : 0 < ε) : Sep (centers B δ ε) 1 univ := by
  have co (η s : Bool) (i : RowId m) : 2*1 < dist (core B ε η) (outer B δ ε s i) := by
    apply lt_of_lt_of_le _ (zdist B _ _)
    rw [core_z,outer_z,zero_sub,abs_neg,level,abs_mul,sign_abs,one_mul]
    linarith [ht_low i,le_abs_self (ht i)]
  refine ⟨zero_lt_one,?_⟩
  rintro (η|⟨s,i⟩) _ (μ|⟨u,j⟩) _ ne
  · simp only [centers,core,dist_eq_norm,← sub_smul,norm_smul,xn,Real.norm_eq_abs,mul_one]
    cases η <;> cases μ <;> simp [sign] at ne ⊢
    all_goals rw [lt_abs]; first | left; nlinarith | right; nlinarith
  · exact co η u j
  · rw [dist_comm]; exact co μ s i
  apply lt_of_lt_of_le _ (zdist B _ _)
  rw [centers,centers,outer_z,outer_z,level,level]
  by_cases eq : s=u
  · subst u
    have ij : i ≠ j := by rintro rfl; contradiction
    rw [← mul_sub,abs_mul,sign_abs,one_mul]
    linarith [height_diff i j ij]
  cases s <;> cases u <;> simp [sign] at eq ⊢
  all_goals rw [lt_abs]; first | left; linarith [ht_low i,ht_low j] | right; linarith [ht_low i,ht_low j]

theorem support {p c v : E} (h : dist p c ≤ 1) (hp : ‖v‖ < ⟪v,c⟫) : 0 < ⟪v,p⟫ := by
  have k := (real_inner_le_norm v (c-p)).trans (mul_le_mul_of_nonneg_left
    (show ‖c-p‖ ≤ 1 by rwa [← dist_eq_norm,dist_comm]) (norm_nonneg v))
  rw [inner_sub_right] at k
  linarith

theorem centerForce (he : 0 < ε) (η s : Bool) {p : E} (h : dist p (core B ε η) ≤ 1) :
    0 < sign η * ⟪X B - (ε*sign s) • Z B,p⟫ := by
  rw [← real_inner_smul_left]
  apply support h
  have k : 0 < 1+ε^2/2 := by positivity
  rw [core,real_inner_smul_left,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    zx,real_inner_self_eq_norm_sq,xn,norm_smul,Real.norm_eq_abs,sign_abs,one_mul]
  simp only [mul_zero,sub_zero,one_pow,mul_one,← mul_assoc,sign_mul,one_mul]
  apply (sq_lt_sq₀ (norm_nonneg _) k.le).mp
  rw [norm_sub_sq_real,real_inner_smul_right,xz,xn,norm_smul,zn,mul_one,Real.norm_eq_abs,sq_abs,
    mul_pow,sign_sq]
  linarith [cSupport ε he]

theorem farForce (he : 0 < ε) (ed : ε < δ) (s : Bool) (i : RowId m)
    {p : E} (h : dist p (outer B δ ε s i) ≤ 1) :
    ⟪X B - (ε*sign s) • Z B,p⟫ < ⟪Q B i,p⟫ := by
  have k : 0 < ⟪N B i + (ε*sign s) • Z B,p⟫ := by
    apply support h
    have e : ⟪N B i + (ε*sign s) • Z B,outer B δ ε s i⟫ = ‖N B i‖+δ*ε*ht i := by
      rw [inner_add_left,real_inner_smul_left,outer_z,outer,inner_add_right,inner_add_right,
        real_inner_smul_right,real_inner_smul_right,nz,nx,normal,real_inner_smul_right,
        real_inner_self_eq_norm_sq,level]
      have v := np B i
      rw [show ‖N B i‖⁻¹ * ‖N B i‖^2 = ‖N B i‖ by field_simp]
      linear_combination ε*ht i * sign_sq s
    rw [e]
    have hp := he.trans ed
    have ht' := show 2 ≤ ht i by linarith [ht_low i]
    apply (sq_lt_sq₀ (norm_nonneg _) (by have ht0 : 0 < ht i := (by linarith); positivity)).mp
    rw [norm_add_sq_real,real_inner_smul_right,nz,norm_smul,zn,mul_one,Real.norm_eq_abs,sq_abs,mul_pow,sign_sq]
    linarith [rSupport _ _ _ _ (nn B i) ht' hp he ed]
  rw [N,inner_add_left,inner_sub_left] at k
  rw [inner_sub_left]; linarith
