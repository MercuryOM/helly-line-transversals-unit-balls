import Agree
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

variable [FiniteDimensional ℝ E]
theorem parallelCase (_h : Sep P r s) (big : finrank ℝ E + 1 < s.card) (D : Axis E)
    (hyp : ∀ t ⊆ s, t.card < s.card → ∃ M, RowOK P r R t M ∧ D.v = M.v) :
    ∃ M, RowOK P r R s M := by
  let C := fun i => {p : E | ‖D.w (P i)-p‖ ≤ r}
  have cv (i : ι) (_ : i ∈ s) : Convex ℝ (C i) := by
    have eq : C i = Metric.closedBall (D.w (P i)) r := by
      ext p; simp [C,Metric.mem_closedBall,dist_comm p,dist_eq_norm]
    rw [eq]; exact convex_closedBall _ _
  obtain ⟨p,hp⟩ := Convex.helly_theorem' cv (by
    intro t ht sz
    obtain ⟨K,k,e⟩ := hyp t ht (sz.trans_lt big)
    refine ⟨D.w 0-K.w 0,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    change ‖D.w (P i)-(D.w 0-K.w 0)‖ ≤ r
    rw [show D.w (P i)-(D.w 0-K.w 0) = K.w (P i) by
      unfold Axis.w Axis.atT Axis.t; simp only [e,inner_sub_right]; module]
    exact k.1 i hi)
  let A : Axis E := ⟨D.o+p,D.v,D.unit⟩
  refine ⟨A,fun i hi => ?_,fun i hi j hj ne => ?_⟩
  · apply Axis.hit_of_mem (a := D.t (P i))
    change dist (D.o+p+D.t (P i) • D.v) (P i) ≤ r
    rw [dist_comm,dist_eq_norm,show P i - (D.o+p+D.t (P i) • D.v) = D.w (P i)-p by
      unfold Axis.w Axis.atT; abel]
    exact (Set.mem_iInter₂.mp hp i hi : p ∈ C i)
  classical
  obtain ⟨K,k,e⟩ := hyp {i,j} (by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption) (by
    rw [card_pair ne]
    have b : 0 < finrank ℝ E := by
      have : Nontrivial E := ⟨D.v,0,by intro e; have := D.unit; simp [e] at this⟩
      exact Module.finrank_pos
    omega)
  rw [k.2 i (by simp) j (by simp) ne,← sub_pos,← sub_pos (b := A.t (P i)),K.sub_t,A.sub_t,
    show A.v = K.v from e]

theorem sweep [DecidableEq ι] (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (h : Sep P r s) (big : 2*d ≤ s.card)
    (hyp : ∀ i ∈ s, ∃ L, RowOK P r R (s.erase i) L)
    (bad : ¬ ∃ L, RowOK P r R s L) (D : Axis E) (a : ι) (ha : a ∈ s)
    (dd : RowOK P r R (s.erase a) D) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ¬ RowOK P r R (s.erase i) D ∧
      ∃ K, Fits P r s K ∧ RowOK P r R (s.erase i) K ∧ RowOK P r R (s.erase j) K := by
  classical
  have sel (i : ι) (hi : i ∈ s) : ∃ M, RowOK P r R (s.erase i) M ∧
      ∀ K, RowOK P r R (s.erase i) K → ⟪D.v,K.v⟫ ≤ ⟪D.v,M.v⟫ := by
    obtain ⟨L,l⟩ := hyp i hi
    exact best (h.sub (erase_subset _ _)) (card_pos.mp (by rw [card_erase_of_mem hi]; omega)) D.v l
  have : Nonempty (Axis E) := ⟨D⟩
  choose! W ok opt using sel
  obtain ⟨i,hi,least⟩ := exists_min_image s (fun i => ⟪D.v,(W i).v⟫) ⟨a,ha⟩
  have pos : 0 < ⟪D.v,(W i).v⟫ := by
    apply near (h.sub (show (s.erase i).erase a ⊆ s from (erase_subset _ _).trans (erase_subset _ _)))
      (dd.sub (by rw [erase_right_comm]; exact erase_subset _ _))
      ((ok i hi).sub (erase_subset _ _))
    have u := show (s.erase i).card - 1 ≤ ((s.erase i).erase a).card from card_sub_one_le_card_erase
    rw [card_erase_of_mem hi] at u
    omega
  by_cases eq : D.v = (W i).v
  · exfalso; apply bad; apply parallelCase h (by omega) D
    intro t ht size
    obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card size
    refine ⟨W j,(ok j hj).sub (subset_erase.mpr ⟨ht,jn⟩),?_⟩
    by_contra ne
    have k := least j hj
    rw [← eq,real_inner_self_eq_norm_sq,D.unit] at k
    linarith [dotLt ne]
  have gn : gain (W i) D.v ≠ 0 := by
    intro e
    have a := sub_eq_zero.mp (show D.v-⟪(W i).v,D.v⟫ • (W i).v = 0 from e)
    have b := congrArg norm a
    rw [norm_smul,Real.norm_eq_abs,real_inner_comm,abs_of_pos pos,D.unit,(W i).unit] at b
    linarith [dotLt eq]
  by_contra no
  have sh := h.sub (erase_subset i s)
  obtain ⟨p,q,hq,hp⟩ := together (P := P) (s := s.erase i) (L := W i) (r := r) d hd hd3 D.v (by
    intro t ht size
    obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < (s.erase i).card by rw [card_erase_of_mem hi]; omega)
    obtain ⟨ji,js⟩ := mem_erase.mp hj
    have ne : (W i).v = (W j).v → ∃ z, (W i).w z ≠ (W j).w z := by
      intro same
      by_contra! e
      apply no
      refine ⟨i,hi,j,js,ji.symm,?_,W i,?_,ok i hi,?_⟩
      · intro good
        have k := opt i hi D good
        rw [real_inner_self_eq_norm_sq,D.unit] at k
        linarith [dotLt eq]
      · intro x hx
        by_cases xi : x = i
        · subst x; unfold Axis.Hit; rw [e]; exact (ok j js).1 i (mem_erase.mpr ⟨ji.symm,hi⟩)
        exact (ok i hi).1 x (mem_erase.mpr ⟨xi,hx⟩)
      refine ⟨fun x hx => ?_,fun x hx y hy xy => ?_⟩
      · unfold Axis.Hit; rw [e]; exact (ok j js).1 x hx
      rw [(ok j js).2 x hx y hy xy,← sub_pos,← sub_pos (b := (W i).t (P x)),Axis.sub_t,Axis.sub_t,same]
    have tf := transfer (sh.sub (erase_subset j _)) ((ok i hi).sub (erase_subset j _))
      ((ok j js).sub (by rw [erase_right_comm]; exact erase_subset _ _))
      (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega) pos (least j js) gn ne
    obtain ⟨p,q,g,k⟩ := tf
    exact ⟨p,q,g,fun x hx => k x (mem_erase.mpr ⟨fun e => jn (e ▸ hx),ht hx⟩)⟩)
  obtain ⟨K,hK,gt⟩ := improve sh (ok i hi) pos hp hq
  exact gt.not_ge (opt i hi K hK)
#print axioms sweep
