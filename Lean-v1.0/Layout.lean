import Base
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

abbrev RowId (m : ℕ) := Option (Fin m × Bool)
abbrev Label (m : ℕ) := Bool ⊕ (Bool × RowId m)
abbrev Coord (m : ℕ) := Option (Option (Fin m))
abbrev Axes (m : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  OrthonormalBasis (Coord m) ℝ E

def sign : Bool → ℝ | true => 1 | false => -1
@[simp] theorem sign_sq (s : Bool) : (sign s)^2 = 1 := by cases s <;> norm_num [sign]
@[simp] theorem sign_mul (s : Bool) : sign s * sign s = 1 := by rw [← sq,sign_sq]
@[simp] theorem sign_abs (s : Bool) : |sign s| = 1 := by cases s <;> norm_num [sign]

def layer : RowId m → ℕ
  | none => m+1
  | some (j,false) => j.val + 1
  | some (j,true) => m+2+j.val
def ht (i : RowId m) : ℝ := 4*(layer i : ℝ)
def mid (m : ℕ) : ℝ := ht (m := m) none
def level (s : Bool) (i : RowId m) := sign s * ht i

theorem ht_low (i : RowId m) : 4 ≤ ht i := by
  have h : 1 ≤ layer i := by
    rcases i with _|⟨j,b⟩
    · simp [layer]
    cases b <;> simp [layer]
    omega
  unfold ht
  linarith [show (1:ℝ) ≤ layer i by exact_mod_cast h]

theorem ht_high (i : RowId m) : ht i < 2*mid m := by
  have h : layer i < 2*(m+1) := by
    rcases i with _|⟨j,b⟩; simp [layer]; cases b <;> simp [layer] <;> omega
  unfold mid ht
  rw [show layer (m := m) none = m+1 from rfl]
  push_cast
  have e : (layer i : ℝ) < 2*(m+1:ℝ) := by exact_mod_cast h
  linarith

theorem height_diff (i j : RowId m) (ne : i ≠ j) : 4 ≤ |ht i-ht j| := by
  have e : layer i ≠ layer j := by
    rcases i with _|⟨x,b⟩ <;> rcases j with _|⟨y,c⟩ <;>
      try contradiction
    all_goals
      try cases b
    all_goals
      try cases c
    all_goals simp [layer,Prod.ext_iff,Fin.ext_iff] at *
    all_goals omega
  unfold ht
  rcases lt_or_gt_of_ne e with k|k
  · have a : (layer i : ℝ)+1 ≤ layer j := by exact_mod_cast k
    linarith [neg_le_abs (4*(layer i : ℝ)-4*layer j)]
  have a : (layer j : ℝ)+1 ≤ layer i := by exact_mod_cast k
  linarith [le_abs_self (4*(layer i : ℝ)-4*layer j)]

variable (B : Axes m E)
def Z := B none
def X := B (some none)
def Y (j : Fin m) := B (some (some j))
def Q : RowId m → E
  | none => -∑ j, Y B j
  | some (j,_) => Y B j
def N (i : RowId m) := Q B i - X B
def normal (i : RowId m) := ‖N B i‖⁻¹ • N B i

@[simp] theorem zn : ‖Z B‖ = 1 := B.orthonormal.1 _
@[simp] theorem xn : ‖X B‖ = 1 := B.orthonormal.1 _
@[simp] theorem zx : ⟪Z B,X B⟫ = 0 := by simp [X,Z,B.inner_eq_ite]
@[simp] theorem xz : ⟪X B,Z B⟫ = 0 := by rw [real_inner_comm,zx]
@[simp] theorem zy (j : Fin m) : ⟪Z B,Y B j⟫ = 0 := by simp [Z,Y,B.inner_eq_ite]
@[simp] theorem xy (j : Fin m) : ⟪X B,Y B j⟫ = 0 := by simp [X,Y,B.inner_eq_ite]
@[simp] theorem yy (j k : Fin m) : ⟪Y B j,Y B k⟫ = if j=k then 1 else 0 := by simp [Y,B.inner_eq_ite]
@[simp] theorem zq (i : RowId m) : ⟪Z B,Q B i⟫ = 0 := by
  rcases i with _|⟨j,b⟩ <;> simp [Q,inner_sum]
@[simp] theorem xq (i : RowId m) : ⟪X B,Q B i⟫ = 0 := by
  rcases i with _|⟨j,b⟩ <;> simp [Q,inner_sum]
@[simp] theorem nz (i : RowId m) : ⟪N B i,Z B⟫ = 0 := by rw [real_inner_comm]; simp [N,inner_sub_right]
@[simp] theorem nx (i : RowId m) : ⟪N B i,X B⟫ = -1 := by
  rw [real_inner_comm]; simp [N,inner_sub_right]
theorem nn (i : RowId m) : 1 ≤ ‖N B i‖ := by simpa using abs_real_inner_le_norm (N B i) (X B)
theorem np (i : RowId m) : 0 < ‖N B i‖ := zero_lt_one.trans_le (nn B i)
@[simp] theorem normal_unit (i : RowId m) : ‖normal B i‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (np B i)),inv_mul_cancel₀ (np B i).ne']
@[simp] theorem normal_z (i : RowId m) : ⟪Z B,normal B i⟫ = 0 := by
  rw [normal,real_inner_smul_right,real_inner_comm,nz,mul_zero]

def core (ε : ℝ) (η : Bool) := (sign η*(1+ε^2/2)) • X B
def outer (δ ε : ℝ) (s : Bool) (i : RowId m) :=
  level s i • Z B + (normal B i + ((1-δ)*ε*ht i) • X B)
def centers (δ ε : ℝ) : Label m → E
  | .inl η => core B ε η
  | .inr (s,i) => outer B δ ε s i
@[simp] theorem core_z (ε : ℝ) (s : Bool) : ⟪Z B,core B ε s⟫ = 0 := by simp [core,real_inner_smul_right]
@[simp] theorem outer_z (δ ε : ℝ) (s : Bool) (i : RowId m) :
    ⟪Z B,outer B δ ε s i⟫ = level s i := by
  simp [outer,inner_add_right,real_inner_smul_right]

theorem zdist (x y : E) : |⟪Z B,x⟫-⟪Z B,y⟫| ≤ dist x y := by
  rw [← inner_sub_right,dist_eq_norm]
  simpa using abs_real_inner_le_norm (Z B) (x-y)
