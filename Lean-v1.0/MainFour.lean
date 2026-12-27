import Mathlib.Tactic.FinCases
import Triple
import Shrink
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1000000
variable {a b c d : E} {L M : Axis E}

theorem contradiction4 (l : Row L a b c d) (m : Row M a c d b)
    (cl : Cases (L.w a) (L.w b) (L.w c) (L.w d))
    (cm : Cases (M.w a) (M.w c) (M.w d) (M.w b)) : False := by
  have da : G a c ≤ G a b := by
    have h := Axis.distance m.ab m.bc m.cd
    unfold G
    linarith [show 0 ≤ gap (1/2) c d from nonnegG m.bc,show 0 ≤ gap (1/2) d b from nonnegG m.cd]
  have low : 5/4 * Real.sqrt (G a b) < G a d-G b c-G a b := by
    rcases cl with pin|pin|pin|pin|arc
    · exact pin_abc l pin
    · exact (pin_skip l m.ac m.cd pin).elim
    · exact (unique l.ac m.ab m.bc pin l.bc.2.2.2 m.bd.2.2.2).elim
    · exact (pin_last l.ab pin l.bd (endpoint (Pair.rev m.cd) (Pair.rev m.ac))).elim
    · exact lower (frame_of_arc l arc).some da (absmall l m)
  rcases cm with pin|pin|pin|pin|arc
  · exact unique (L := M.rev) (M := L.rev) (Pair.rev m.bc) (Pair.rev l.cd) (Pair.rev l.ac) (by simp only [Axis.rev_w]; exact ⟨by rw [pin.2.2,pin.1],by rw [pin.2.2,pin.2.1],pin.2.2.symm⟩) (b := b) (by simp [m.bd.2.2.2]) (by simp [l.bc.2.2.2])
  · exact pin_skip m l.ab l.bc pin
  · exact pin_adb l m pin
  · exact pin_last m.ab pin m.bd (endpoint (Pair.rev l.bc) (Pair.rev l.ab))
  · have up := upper (frame_of_arc m arc).some (nonnegG m.ad)
    rw [show G c b = G b c by unfold G gap; rw [dist_comm]] at up
    exact low.not_ge up

variable {P : Four → E} {r : ℝ} {σ : Equiv.Perm Four}

theorem scale_legal (h : Legal P r L) {k : ℝ} (hk : 0 < k) :
    ∃ K, Legal (fun i => k • P i) (k*r) K := by
  let K : Axis E := ⟨k • L.o,L.v,L.unit⟩
  have e (i : Four) : K.t (k • P i) = k*L.t (P i) := by
    change ⟪L.v,k • P i-k • L.o⟫ = _
    rw [← smul_sub,real_inner_smul_right]; rfl
  refine ⟨K,fun i => ?_,fun {i j} ij => ?_⟩
  · unfold Axis.Hit Axis.w Axis.atT
    rw [e,show k • P i-(K.o+(k*L.t (P i)) • K.v) = k • L.w (P i) by
      unfold K Axis.w Axis.atT; dsimp; module,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (h.1 i) hk.le
  · simp only [Function.comp_apply,e]
    exact mul_lt_mul_of_pos_left (h.2 ij) hk

theorem unscale {k : ℝ} (hk : 0 < k) (op : InteriorLine (fun i => k • P i) (k*r)) :
    InteriorLine P r := by
  obtain ⟨o,v,t,ht,h⟩ := op
  refine ⟨k⁻¹ • o,k⁻¹ • v,t,ht,fun i => ?_⟩
  apply lt_of_mul_lt_mul_left _ hk.le
  rw [show ∀ z : E, k*‖z‖ = ‖k • z‖ from fun z => by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk],smul_sub,smul_add,
    smul_inv_smul₀ hk.ne',smul_comm k (t i),smul_inv_smul₀ hk.ne']
  exact h i

theorem normalize (h : Both P r σ) :
    ∃ Q : Four → E, Both Q (1/2) σ := by
  obtain ⟨fam,⟨L,l⟩,⟨M,m⟩,nL,nM⟩ := h
  let k := (1/2)/r
  have hk : 0 < k := div_pos (by norm_num) fam.1
  refine ⟨fun i => k • P i,?_⟩
  rw [show (1:ℝ)/2 = k*r from (div_mul_cancel₀ _ fam.1.ne').symm]
  refine ⟨⟨mul_pos hk fam.1,fun i j ij => ?_⟩,scale_legal l hk,scale_legal m hk,
    fun op => nL (unscale hk op),fun op => nM (unscale (P := P ∘ σ) hk op)⟩
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk,← dist_eq_norm]
  linarith [mul_le_mul_of_nonneg_left (fam.2 i j ij) hk.le]

def cycle : Equiv.Perm Four where
  toFun := ![0,2,3,1]
  invFun := ![0,3,1,2]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

theorem Legal.row (h : Legal P (1/2) L) (fam : Family P (1/2)) :
    Row L (P 0) (P 1) (P 2) (P 3) := by
  have pair (i j : Four) (ij : i < j) : Pair L (P i) (P j) :=
    ⟨h.1 i,h.1 j,fam.2 i j ij.ne,h.2 ij⟩
  constructor <;> apply pair <;> decide

theorem forbidden [FiniteDimensional ℝ E] (fam : Family P r) (l : Legal P r L)
    (m : Legal (P ∘ cycle) r M) : False := by
  obtain ⟨_,_,h⟩ := shrink (σ := cycle) ⟨rfl,1,3,by decide,by decide⟩
    ⟨rfl,1,2,by decide,by decide⟩ fam l m
  obtain ⟨Q,f,⟨A,ha⟩,⟨B,hb⟩,ca,cb⟩ := normalize h
  exact contradiction4 (ha.row f) (hb.row (f.perm cycle)) (critical ha ca) (critical hb cb)
#print axioms forbidden
end FourBalls
