import Rescue
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

variable (B : Axes m E) {δ : ℝ} {A V : E}

def tilt (s : Bool) (δ : ℝ) (V : E) := (sign s*(1+δ)) • X B + δ • V
def path (s : Bool) (δ ε : ℝ) (A V : E) (t : ℝ) :=
  ε • (δ • A) + t • (Z B + ε • tilt B s δ V)

theorem coreHit (s η : Bool) (a : Side B A) (v : Side B V)
    (hd : 0 < δ) (small : δ*‖A‖^2 < 2) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ t, dist (path B s δ ε A V t) (core B ε η) < 1 := by
  let k := sign η*sign s
  let U := fun ε : ℝ => k • Z B + (ε*sign η*(1/2+δ)) • X B + δ • (A + (ε*k) • V)
  have hk : |k| = 1 := by simp [k,abs_mul]
  have e : ‖U 0‖^2 < 1+2*δ := by
    simp only [U,zero_mul,zero_smul,add_zero,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      a.2,norm_smul,Real.norm_eq_abs,hk,zn,mul_pow,sq_abs]
    linarith [mul_lt_mul_of_pos_left small hd]
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖U ε‖^2 < 1+2*δ :=
    ((show ContinuousAt (fun ε => ‖U ε‖^2) 0 by unfold U; fun_prop).eventually_lt
      continuousAt_const e).filter_mono nhdsWithin_le_nhds
  filter_upwards [ev,self_mem_nhdsWithin] with ε hε h0
  have pos : 0 < ε := h0
  refine ⟨ε*k,?_⟩
  have eq : core B ε η - path B s δ ε A V (ε*k) = sign η • X B - ε • U ε := by
    unfold core path tilt U k
    linear_combination (norm := module)
      congrArg (fun t : ℝ => t • ((-ε^2*sign η*(1+δ)) • X B)) (sign_sq s)
  have ip : ⟪sign η • X B,U ε⟫ = ε*(1/2+δ) := by
    simp only [U,real_inner_smul_left,inner_add_right,real_inner_smul_right,xz,a.1,v.1,
      real_inner_self_eq_norm_sq,xn]
    linear_combination ε*(1/2+δ) * sign_sq η
  rw [dist_comm,dist_eq_norm,eq,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
      norm_sub_sq_real,real_inner_smul_right,ip,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      sign_abs,xn,mul_pow,mul_pow,sq_abs]
  linarith only [mul_lt_mul_of_pos_left hε (sq_pos_of_pos pos)]

theorem outerHit (s u : Bool) (j : RowId m) (a : Side B A) (v : Side B V)
    (good : 0 < δ*(⟪Q B j,A⟫+level u j*⟪Q B j,V⟫)+(1-δ)*ht j-level u j*sign s*(1+δ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ t, dist (path B s δ ε A V t) (outer B δ ε u j) < 1 := by
  let y := δ • A + level u j • tilt B s δ V - ((1-δ)*ht j) • X B
  have ny : 0 < ⟪normal B j,y⟫ := by
    rw [normal,real_inner_smul_left]
    apply mul_pos (inv_pos.mpr (np B j))
    unfold y tilt
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,nx,
      show ⟪N B j,A⟫ = ⟪Q B j,A⟫ by rw [N,inner_sub_left,a.1,sub_zero],
      show ⟪N B j,V⟫ = ⟪Q B j,V⟫ by rw [N,inner_sub_left,v.1,sub_zero]]
    linarith
  filter_upwards [inward zero_lt_one (normal_unit B j).le (fun _ => ny)] with ε h
  refine ⟨level u j,?_⟩
  rw [dist_comm,dist_eq_norm,show outer B δ ε u j-path B s δ ε A V (level u j) =
      normal B j-ε • y by unfold path outer y; module]
  exact h

theorem goodSlope (s u : Bool) (i j : RowId m) (ne : (u,j) ≠ (s,i))
    (h : j ≠ i → 2*ht j < ⟪Q B j,A⟫+level s j*⟪Q B j,V⟫) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ*(⟪Q B j,A⟫+level u j*⟪Q B j,V⟫)+(1-δ)*ht j-level u j*sign s*(1+δ) := by
  by_cases e : u=s
  · subst u
    specialize h (by rintro rfl; contradiction)
    filter_upwards [self_mem_nhdsWithin] with δ hd
    rw [show level s j*sign s = ht j by unfold level; linear_combination ht j * sign_sq s]
    linarith [mul_lt_mul_of_pos_left h (show 0 < δ from hd)]
  have g : level u j*sign s = -ht j := by
    cases s <;> cases u <;> simp [level,sign] at *
  simp only [g]
  exact (continuousAt_const.eventually_lt
    (show ContinuousAt (fun δ : ℝ => δ*(⟪Q B j,A⟫+level u j*⟪Q B j,V⟫)+(1-δ)*ht j- -ht j*(1+δ)) 0
      by fun_prop) (by linarith [ht_low j])).filter_mono nhdsWithin_le_nhds
