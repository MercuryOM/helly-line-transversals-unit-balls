import Improve
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

theorem nearTriple {a b c : E} (x : L.Pair r a b) (y : L.Pair r b c)
    (z : M.Pair r a b) (w : M.Pair r b c) : 0 < ⟪L.v,M.v⟫ := by
  have aux (K : Axis E) (k : K.Pair r a b) (j : K.Pair r b c) :
      ‖c-a‖^2 < 2*⟪K.v,c-a⟫^2 := by
    rw [← K.sub_t,← dist_eq_norm,dist_comm,K.split]
    linarith [(sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr (k.2.2.2.trans j.2.2.2).le)).mpr
      (Axis.acute k j)]
  have hx := aux L x y
  have hy := aux M z w
  have hp : 0 < ⟪L.v,c-a⟫ := by rw [← L.sub_t]; exact sub_pos.mpr (x.2.2.2.trans y.2.2.2)
  have hq : 0 < ⟪M.v,c-a⟫ := by rw [← M.sub_t]; exact sub_pos.mpr (z.2.2.2.trans w.2.2.2)
  by_contra! e
  have n := sq_nonneg ‖c-a-(⟪L.v,c-a⟫ • L.v+⟪M.v,c-a⟫ • M.v)‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm L.v (c-a),real_inner_comm M.v (c-a),real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,L.unit,M.unit,mul_one,mul_one,sq_abs,sq_abs] at n
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hp hq).le e]

theorem near (h : Sep P r s) (l : RowOK P r R s L) (m : RowOK P r R s M)
    (size : 2 < s.card) : 0 < ⟪L.v,M.v⟫ := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp size
  have pair (a b : ι) (ha : a ∈ s) (hb : b ∈ s) (ab : L.t (P a) < L.t (P b)) :
      L.Pair r (P a) (P b) ∧ M.Pair r (P a) (P b) := by
    have ne : a ≠ b := fun e => ab.ne (congrArg (L.t ∘ P) e)
    have sep := (h.2 a ha b hb ne).le
    exact ⟨⟨l.1 a ha,l.1 b hb,sep,ab⟩,⟨m.1 a ha,m.1 b hb,sep,
      (m.2 a ha b hb ne).mp ((l.2 a ha b hb ne).mpr ab)⟩⟩
  have go (a b c : ι) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
      (ab : L.t (P a) < L.t (P b)) (bc : L.t (P b) < L.t (P c)) : 0 < ⟪L.v,M.v⟫ :=
    nearTriple (pair a b ha hb ab).1 (pair b c hb hc bc).1 (pair a b ha hb ab).2 (pair b c hb hc bc).2
  rcases (l.1.ne h hi hj ij).lt_or_gt with a|a
  · rcases (l.1.ne h hj hk jk).lt_or_gt with b|b
    · exact go _ _ _ hi hj hk a b
    rcases (l.1.ne h hi hk ik).lt_or_gt with c|c
    · exact go _ _ _ hi hk hj c b
    exact go _ _ _ hk hi hj c a
  rcases (l.1.ne h hi hk ik).lt_or_gt with b|b
  · exact go _ _ _ hj hi hk a b
  rcases (l.1.ne h hj hk jk).lt_or_gt with c|c
  · exact go _ _ _ hj hk hi c b
  exact go _ _ _ hk hj hi c a

theorem dotLt (h : L.v ≠ M.v) : ⟪L.v,M.v⟫ < 1 := by
  have e := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  rw [norm_sub_sq_real,L.unit,M.unit] at e
  linarith

theorem transfer {u : E} (h : Sep P r s) (l : RowOK P r R s L) (m : RowOK P r R s M)
    (size : 2 < s.card) (pos : 0 < ⟪u,L.v⟫) (le : ⟪u,L.v⟫ ≤ ⟪u,M.v⟫)
    (gn : gain L u ≠ 0) (ne : L.v = M.v → ∃ z, L.w z ≠ M.w z) :
    ∃ p q, 0 < ⟪gain L u,q⟫ ∧ Push P r s L p q := by
  by_cases eq : L.v = M.v
  · obtain ⟨z,hz⟩ := ne eq
    let p := L.w z - M.w z
    let q := gain L u
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, Push P r s L p (t • q) := by
      apply s.eventually_all.mpr
      intro i hi
      by_cases hit : ‖L.w (P i)‖ = r
      · have e : M.w (P i) = L.w (P i)-p := by
          unfold p Axis.w Axis.atT Axis.t
          simp only [eq,inner_sub_right]
          module
        have k := (m.1 i hi).sq
        rw [e,norm_sub_sq_real,hit] at k
        have x : 0 < ⟪L.w (P i),p⟫ := by
          linarith [sq_pos_of_pos (norm_pos_iff.mpr (show p ≠ 0 from sub_ne_zero.mpr hz))]
        have d : ContinuousAt (fun t : ℝ => ⟪L.w (P i),p+L.t (P i) • t • q⟫) 0 := by fun_prop
        exact ((continuousAt_const.eventually_lt d (by simpa using x)).filter_mono nhdsWithin_le_nhds).mono fun _ a _ => a
      exact Eventually.of_forall fun _ h => (hit h).elim
    obtain ⟨t,ht,hp⟩ := (ev.and self_mem_nhdsWithin).exists
    refine ⟨p,t • q,?_,ht⟩
    unfold q
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_pos hp (sq_pos_of_pos (norm_pos_iff.mpr gn))
  obtain ⟨F⟩ := frameOf (near h l m size) eq
  obtain ⟨p,hp⟩ := F.slide h m.1 (l.sync m h)
  refine ⟨p,F.θ • F.e,?_,hp⟩
  rw [real_inner_smul_right]
  apply mul_pos F.lo
  have g : 0 < ⟪gain L u,M.v⟫ := by
    rw [gain,inner_sub_left,real_inner_smul_left,real_inner_comm u L.v]
    linarith [mul_lt_mul_of_pos_left (dotLt eq) pos]
  rw [F.rot,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm L.v,gain_ort,mul_zero,zero_add] at g
  exact pos_of_mul_pos_right g (Real.sin_pos_of_pos_of_lt_pi F.lo (by linarith [F.lo,F.hi])).le
