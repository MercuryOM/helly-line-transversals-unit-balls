import Combine
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

theorem Fits.ne (h : Fits P r s L) (sep : Sep P r s) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) : L.t (P i) ≠ L.t (P j) := by
  intro e
  have a := (Axis.transverse (h i hi) (h j hj)).trans_lt (sep.2 i hi j hj ij)
  have b := L.split (P i) (P j)
  rw [e,sub_self] at b
  linarith [(sq_lt_sq₀ (norm_nonneg _) dist_nonneg).mpr a]

def RowOK (P : ι → E) (r : ℝ) (R : ι → ι → Prop) (s : Finset ι) (L : Axis E) :=
  Fits P r s L ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i j ↔ L.t (P i) < L.t (P j))

theorem RowOK.sub {t : Finset ι} (h : RowOK P r R s L) (k : t ⊆ s) : RowOK P r R t L :=
  ⟨h.1.sub k,fun i hi j hj => h.2 i (k hi) j (k hj)⟩

theorem RowOK.sync (l : RowOK P r R s L) (m : RowOK P r R s M) (h : Sep P r s)
    (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (ne : i ≠ j) :
    0 < (L.t (P i)-L.t (P j))*(M.t (P i)-M.t (P j)) := by
  have eq := (l.2 i hi j hj ne).symm.trans (m.2 i hi j hj ne)
  rcases (l.1.ne h hi hj ne).lt_or_gt with a|a
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr a) (sub_neg.mpr (eq.mp a))
  exact mul_pos (sub_pos.mpr a) (sub_pos.mpr ((m.2 j hj i hi ne.symm).mp ((l.2 j hj i hi ne.symm).mpr a)))

theorem best [FiniteDimensional ℝ E] (h : Sep P r s) (sn : s.Nonempty) (u : E)
    (ok : RowOK P r R s L) :
    ∃ M, RowOK P r R s M ∧ ∀ K, RowOK P r R s K → ⟪u,K.v⟫ ≤ ⟪u,M.v⟫ := by
  obtain ⟨a,ha⟩ := sn
  let : CompactSpace (Metric.closedBall (0:E) r) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (Metric.sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let A : Params E r → Axis E := fun v => ⟨P a + v.1.val,v.2.val,by simp⟩
  let S := {v | Fits P r s (A v) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j →
    (A v).t (P i) ≤ (A v).t (P j)}
  have cl : IsClosed S := by
    unfold S Fits A Axis.Hit Axis.w Axis.atT Axis.t
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)) (isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop))
  have incl (K : Axis E) (k : RowOK P r R s K) : ∃ v ∈ S, (A v).v = K.v := by
    let v : Params E r := (⟨-K.w (P a),by
      rw [Metric.mem_closedBall,dist_zero_right,norm_neg]; exact k.1 a ha⟩,⟨K.v,by simp [K.unit]⟩)
    have eq : (A v).o = K.o+K.t (P a) • K.v := by
      change P a + -K.w (P a) = _
      unfold Axis.w Axis.atT; abel
    have shift (i : ι) : (A v).t (P i) = K.t (P i)-K.t (P a) := by
      unfold Axis.t
      rw [eq,← sub_sub,show (A v).v = K.v from rfl,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,K.unit]
      unfold Axis.t; ring
    refine ⟨v,⟨fun i hi => ?_,fun i hi j hj ij e => ?_⟩,rfl⟩
    · unfold Axis.Hit Axis.w Axis.atT
      rw [eq,shift,show (A v).v = K.v from rfl,
        show K.o + K.t (P a) • K.v + (K.t (P i)-K.t (P a)) • K.v = K.atT (K.t (P i)) by
          unfold Axis.atT; module]
      exact k.1 i hi
    rw [shift,shift]
    exact sub_le_sub ((k.2 i hi j hj ij).mp e).le le_rfl
  obtain ⟨v,hv,_⟩ := incl L ok
  obtain ⟨w,hw,maxw⟩ := cl.isCompact.exists_isMaxOn ⟨v,hv⟩
    (show ContinuousOn (fun v => ⟪u,(A v).v⟫) S by unfold A; fun_prop)
  refine ⟨A w,⟨hw.1,fun i hi j hj ij => ?_⟩,fun K k => ?_⟩
  · constructor
    · exact fun e => (hw.2 i hi j hj ij e).lt_of_ne (hw.1.ne h hi hj ij)
    intro lt
    by_contra bad
    have e := (ok.2 j hj i hi ij.symm).mpr
      ((ok.1.ne h hi hj ij).lt_or_gt.resolve_left (mt (ok.2 i hi j hj ij).mpr bad))
    exact lt.not_ge (hw.2 j hj i hi ij.symm e)
  obtain ⟨x,hx,eq⟩ := incl K k
  rw [← eq]; exact maxw hx

