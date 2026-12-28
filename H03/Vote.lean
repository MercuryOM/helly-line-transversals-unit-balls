import Align
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

variable [DecidableEq ι]
theorem majority (d : ℕ) (big : 4*d-4 < s.card) (hd : 3 ≤ d)
    (W : ι → Axis E) (P : ι → E) :
    ∃ R : ι → ι → Prop, ∀ t ⊆ s, t.card ≤ 2*d-1 →
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ∃ i ∈ s, i ∉ t ∧
      (R x y ↔ (W i).t (P x) < (W i).t (P y)) := by
  classical
  let f := fun x y i => (W i).t (P x) < (W i).t (P y)
  let V := fun x y => (s.erase x).erase y
  refine ⟨fun x y => ((V x y).filter (fun i => ¬f x y i)).card ≤ ((V x y).filter (f x y)).card,?_⟩
  intro t sub sz x hx y hy xy
  let A := (V x y).filter (f x y)
  let B := (V x y).filter (fun i => ¬ f x y i)
  have e : A.card+B.card = s.card-2 := by
    unfold A B V
    rw [card_filter_add_card_filter_not, card_erase_of_mem (mem_erase.mpr ⟨xy.symm,sub hy⟩),
      card_erase_of_mem (sub hx)]; omega
  have z : s.card ≤ (s \ t).card + t.card := by rw [card_sdiff_of_subset sub]; omega
  change ∃ i ∈ s, i ∉ t ∧ (B.card ≤ A.card ↔ f x y i)
  have v : s \ t ⊆ V x y := by
    intro i hi
    obtain ⟨a,c⟩ := mem_sdiff.mp hi
    exact mem_erase.mpr ⟨fun k => c (k.symm ▸ hy),mem_erase.mpr ⟨fun k => c (k.symm ▸ hx),a⟩⟩
  by_cases k : B.card ≤ A.card
  · obtain ⟨i,hi,n⟩ := exists_mem_notMem_of_card_lt_card (show B.card < (s \ t).card by omega)
    exact ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,iff_of_true k
      (by by_contra bad; exact n (mem_filter.mpr ⟨v hi,bad⟩))⟩
  obtain ⟨i,hi,n⟩ := exists_mem_notMem_of_card_lt_card (show A.card < (s \ t).card by omega)
  exact ⟨i,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2,iff_of_false k
    (fun g => n (mem_filter.mpr ⟨v hi,g⟩))⟩

theorem symmetricRule (h : Sep P r s) (W : ι → Axis E) (ok : ∀ i ∈ s, Fits P r (s.erase i) (W i))
    (d : ℕ) (big : 4*d-4 < s.card) (hd : 3 ≤ d) :
    ∃ R : ι → ι → Prop, (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      ∀ t ⊆ s, t.card ≤ 2*d-1 → ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      ∃ i ∈ s, i ∉ t ∧ (R x y ↔ (W i).t (P x) < (W i).t (P y)) := by
  classical
  let := linearOrderOfSTO (α := ι) WellOrderingRel
  obtain ⟨Q,g⟩ := majority d big hd W P
  refine ⟨fun x y => if x < y then Q x y else ¬Q y x,?_,?_⟩
  · intro x y ne
    rcases ne.lt_or_gt with k|k <;> simp [k,k.not_gt]
  intro t sub sz x hx y hy ne
  rcases ne.lt_or_gt with lt|lt
  · simpa only [ite_eq_left lt] using g t sub sz x hx y hy ne
  obtain ⟨i,hi,n,k⟩ := g t sub sz y hy x hx ne.symm
  have f : t ⊆ s.erase i := subset_erase.mpr ⟨sub,n⟩
  have a := (ok i hi).ne (h.sub (erase_subset _ _)) (f hx) (f hy) ne
  exact ⟨i,hi,n,by simp only [ite_eq_right lt.not_gt,k,not_lt,le_iff_lt_or_eq]; simp [a]⟩

variable [FiniteDimensional ℝ E]
theorem voteStep (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (h : Sep P r s) (big : 4*d-4 < s.card)
    (hyp : ∀ i ∈ s, ∃ L, Fits P r (s.erase i) L) : ∃ L, Fits P r s L := by
  classical
  obtain ⟨W,ok,dot⟩ := alignedRows h (by omega) hyp
  obtain ⟨R,sym,g⟩ := symmetricRule h W ok d big hd3
  suffices ∃ L, RowOK P r R s L by exact this.imp fun _ k => k.1
  apply orderedHelly d hd hd3 h
  intro t sub sz
  let V := s \ t
  have actual (i : ι) (hi : i ∈ V) : Fits P r t (W i) :=
    (ok i (mem_sdiff.mp hi).1).sub (subset_erase.mpr ⟨sub,(mem_sdiff.mp hi).2⟩)
  have close {i j x y z w : ι} (hi : i ∈ V) (hj : j ∈ V) (hx : x ∈ t) (hy : y ∈ t)
      (hz : z ∈ t) (hw : w ∈ t) (e : ¬ Match P (W i) (W j) x y) (f : ¬ Match P (W i) (W j) z w) :
      (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
    obtain ⟨si,ni⟩ := mem_sdiff.mp hi
    obtain ⟨sj,nj⟩ := mem_sdiff.mp hj
    have b : t ⊆ (s.erase i).erase j := subset_erase.mpr ⟨subset_erase.mpr ⟨sub,ni⟩,nj⟩
    have p := show (s.erase i).card-1 ≤ ((s.erase i).erase j).card from card_sub_one_le_card_erase
    rw [card_erase_of_mem si] at p
    exact clash (h.sub ((erase_subset _ _).trans (erase_subset _ _)))
      ((ok i si).sub (erase_subset j _)) ((ok j sj).sub (by rw [erase_right_comm]; exact erase_subset _ _))
      (dot i si j sj) (by omega) (b hx) (b hy) (b hz) (b hw) e f
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by unfold V; rw [card_sdiff_of_subset sub]; omega)
  by_cases u : RowOK P r R t (W i)
  · exact ⟨_,u⟩
  have q : ¬ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (R x y ↔ (W i).t (P x) < (W i).t (P y)) :=
    fun e => u ⟨actual i hi,e⟩
  push Not at q
  obtain ⟨x,hx,y,hy,xy,bad⟩ := q
  obtain ⟨j,sj,nj,k⟩ := g t sub sz x hx y hy xy
  have hj : j ∈ V := mem_sdiff.mpr ⟨sj,nj⟩
  have e : ¬ Match P (W i) (W j) x y := by
    intro f
    have c := k.trans f.symm
    rw [← not_lt] at bad
    tauto
  refine ⟨W j,actual j hj,fun z hz w hw zw => ?_⟩
  by_cases same : (x=z ∧ y=w) ∨ (x=w ∧ y=z)
  · rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact k
    rw [sym y x xy.symm,k,not_lt,le_iff_lt_or_eq]
    simp [((actual j hj).ne (h.sub sub) hx hy xy).symm]
  obtain ⟨l,sl,nl,a⟩ := g t sub sz z hz w hw zw
  have hl : l ∈ V := mem_sdiff.mpr ⟨sl,nl⟩
  have v : Match P (W i) (W j) z w := by
    by_contra f; exact same (close hi hj hx hy hz hw e f)
  by_cases p : Match P (W i) (W l) x y
  · have d' : ¬ Match P (W j) (W l) x y := fun b => e (p.trans b.symm)
    exact a.trans (show Match P (W j) (W l) z w from by
      by_contra f; exact same (close hj hl hx hy hz hw d' f)).symm
  have b : Match P (W i) (W l) z w := by
    by_contra f; exact same (close hi hl hx hy hz hw p f)
  exact (a.trans b.symm).trans v

omit [DecidableEq ι] in
theorem upper (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (h : Sep P r s) (hyp : ∀ t ⊆ s, t.card ≤ 4*d-4 → ∃ L, Fits P r t L) :
    ∃ L, Fits P r s L := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases size : s.card ≤ 4*d-4
    · exact hyp s (Subset.refl _) size
    apply voteStep d hd hd3 h (by omega)
    intro i hi
    exact ih _ (erase_ssubset hi) (h.sub (erase_subset _ _)) fun t ht => hyp t (ht.trans (erase_subset _ _))
#print axioms upper
