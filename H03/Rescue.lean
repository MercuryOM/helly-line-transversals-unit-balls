import Exclude
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

variable (B : Axes m E)
def Side (p : E) := ⟪X B,p⟫ = 0 ∧ ⟪Z B,p⟫ = 0
def mass := ∑ j, Y B j
@[simp] theorem yMass (j : Fin m) : ⟪Y B j,mass B⟫ = 1 := by simp [mass,inner_sum]
@[simp] theorem massY (j : Fin m) : ⟪mass B,Y B j⟫ = 1 := by rw [real_inner_comm,yMass]
@[simp] theorem massX : ⟪X B,mass B⟫ = 0 := by simp [mass,inner_sum]
@[simp] theorem massZ : ⟪Z B,mass B⟫ = 0 := by simp [mass,inner_sum]
@[simp] theorem massMass : ⟪mass B,mass B⟫ = (m:ℝ) := by
  change ⟪∑ j, Y B j,mass B⟫ = _
  simp [sum_inner]

theorem rescue (s : Bool) (i : RowId m) :
    ∃ A V, Side B A ∧ Side B V ∧ ∀ j : RowId m, j ≠ i →
      2*ht j < ⟪Q B j,A⟫ + level s j*⟪Q B j,V⟫ := by
  let C := 4*mid m
  have pos : 0 < mid m := lt_of_lt_of_le (by norm_num) (ht_low none)
  have hC : 0 < C := by unfold C; positivity
  have high (j : RowId m) : 2*ht j < C := by unfold C; linarith [ht_high j]
  rcases i with _|⟨k,b⟩
  · refine ⟨C • mass B,0,by simp [Side,real_inner_smul_right],by simp [Side],?_⟩
    rintro (_|⟨j,t⟩) ne
    · contradiction
    simpa [Q,real_inner_smul_right] using high (some (j,t))
  let D := (m+1:ℝ)*C
  let l := -sign b * D
  let A := C • mass B + (-D-mid m*l) • Y B k
  let V := (sign s*l) • Y B k
  refine ⟨A,V,by simp [Side,A,inner_add_right,real_inner_smul_right],
    by simp [Side,V,real_inner_smul_right],?_⟩
  rintro (_|⟨j,t⟩) ne
  · apply (high none).trans_le
    rw [show Q B none = -mass B from rfl,level,show ht (m := m) none = mid m from rfl]
    simp only [A,V,inner_neg_left,inner_add_right,real_inner_smul_right,massMass,massY,mul_one]
    unfold D
    linear_combination mid m*l * sign_sq s
  apply (high (some (j,t))).trans_le
  rw [show Q B (some (j,t)) = Y B j from rfl]
  simp only [A,V,inner_add_right,real_inner_smul_right,yMass,yy,level]
  by_cases e : j = k
  · subst j
    rw [ite_eq_left rfl,mul_one,mul_one,mul_one,
      show sign s * ht (some (k,t)) * (sign s*l) = ht (some (k,t))*l by
        linear_combination ht (some (k,t))*l * sign_sq s]
    have hp : 0 < D := by unfold D; positivity
    have br := bracket k
    unfold l
    cases b <;> cases t <;> simp [sign] at ne ⊢ <;> nlinarith
  simp [e]
#print axioms rescue
