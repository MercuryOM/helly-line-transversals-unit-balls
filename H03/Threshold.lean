import HellyBalls
-- Local extension only. First three lemmas adapted from Vote.lean in H v1.0.
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

variable [DecidableEq ι]
theorem boundaryMajority (d : ℕ) (big : 4*d-4 ≤ s.card) (hd : 3 ≤ d)
    (W : ι → Axis E) (P : ι → E) :
    ∃ R : ι → ι → Prop, ∀ t ⊆ s, t.card ≤ 2*d-2 →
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

theorem boundaryRule (h : Sep P r s) (W : ι → Axis E) (ok : ∀ i ∈ s, Fits P r (s.erase i) (W i))
    (d : ℕ) (big : 4*d-4 ≤ s.card) (hd : 3 ≤ d) :
    ∃ R : ι → ι → Prop, (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      ∀ t ⊆ s, t.card ≤ 2*d-2 → ∀ x ∈ t, ∀ y ∈ t, x ≠ y →
      ∃ i ∈ s, i ∉ t ∧ (R x y ↔ (W i).t (P x) < (W i).t (P y)) := by
  classical
  let := linearOrderOfSTO (α := ι) WellOrderingRel
  obtain ⟨Q,g⟩ := boundaryMajority d big hd W P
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


theorem boundaryRows [FiniteDimensional ℝ E] (d : ℕ) (hd3 : 3 ≤ d)
    (h : Sep P r s) (big : 4*d-4 ≤ s.card)
    (hyp : ∀ i ∈ s, ∃ L, Fits P r (s.erase i) L) :
    ∃ R : ι → ι → Prop, (∀ x y, x ≠ y → (R x y ↔ ¬R y x)) ∧
      ∀ t ⊆ s, t.card ≤ 2*d-2 → ∃ L, RowOK P r R t L := by
  classical
  obtain ⟨W,ok,dot⟩ := alignedRows h (by omega) hyp
  obtain ⟨R,sym,g⟩ := boundaryRule h W ok d big hd3
  refine ⟨R,sym,?_⟩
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


end HB

namespace OrderAudit
open HB
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {R : ι → ι → Prop}
set_option maxHeartbeats 1500000

def Total (s : Finset ι) (R : ι → ι → Prop) : Prop :=
  (∀ i ∈ s, ¬ R i i) ∧
  (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (R i j ↔ ¬ R j i)) ∧
  (∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, R i j → R j k → R i k)

def Reads (P : ι → E) (r : ℝ) (s : Finset ι) (R : ι → ι → Prop) : Prop :=
  ∃ o v : E, ‖v‖ = 1 ∧
    (∀ i ∈ s, ∃ a : ℝ, dist (o + a • v) (P i) ≤ r) ∧
    ∀ i ∈ s, ∀ j ∈ s, R i j → ∀ a b : ℝ,
      dist (o + a • v) (P i) ≤ r → dist (o + b • v) (P j) ≤ r → a < b

theorem reads_iff (h : Sep P r s) (ord : Total s R) :
    Reads P r s R ↔ ∃ L, RowOK P r R s L := by
  constructor
  · rintro ⟨o,v,u,hit,lt⟩
    let L : Axis E := ⟨o,v,u⟩
    have f : Fits P r s L := by
      intro i hi
      obtain ⟨a,ha⟩ := hit i hi
      exact Axis.hit_of_mem (a := a) ha
    have before (i) (hi : i ∈ s) (j) (hj : j ∈ s) (e : R i j) :
        L.t (P i) < L.t (P j) := lt i hi j hj e _ _ (f i hi).mem (f j hj).mem
    refine ⟨L,f,fun i hi j hj ne => ⟨before i hi j hj,fun a => ?_⟩⟩
    exact (ord.2.1 i hi j hj ne).mpr fun b => (before j hj i hi b).not_ge a.le
  rintro ⟨L,f,g⟩
  refine ⟨L.o,L.v,L.unit,fun i hi => ⟨_,(f i hi).mem⟩,?_⟩
  intro i hi j hj ij a b ha hb
  have ne : i ≠ j := by rintro rfl; exact ord.1 i hi ij
  have sep := h.2 i hi j hj ne
  have weak := Axis.ordered sep.le ((g i hi j hj ne).mp ij) (a := a) (b := b) ha hb
  apply weak.lt_of_ne
  rintro rfl
  linarith [dist_triangle_left (P i) (P j) (L.o + a • L.v),dist_comm (P i) (L.o + a • L.v),
    dist_comm (P j) (L.o + a • L.v)]

theorem restrictOrder {t : Finset ι} (ord : Total s R) (sub : t ⊆ s) : Total t R :=
  ⟨fun i hi => ord.1 i (sub hi),fun i hi j hj => ord.2.1 i (sub hi) j (sub hj),
   fun i hi j hj k hk => ord.2.2 i (sub hi) j (sub hj) k (sub hk)⟩

def Test (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (k : ℕ) (keep : Bool) : Prop :=
  ∀ (ι : Type) (P : ι → E) (s : Finset ι) (R : ι → ι → Prop), Apart P r s → Total s R →
    (∀ t ⊆ s, t.card ≤ k → Reads P r t R) →
    if keep then Reads P r s R else Transversal P r s

variable [FiniteDimensional ℝ E]

theorem sufficient (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r)
    (k : ℕ) (hk : 2*d-1 ≤ k) (keep : Bool) : Test E r k keep := by
  intro α C S Q sep ord hyp
  have h := (apart_iff hr).mp sep
  have good := orderedHelly (R := Q) d hd hd3 h (fun t sub sz =>
    (reads_iff (h.sub sub) (restrictOrder ord sub)).mp (hyp t sub (sz.trans hk)))
  cases keep
  · exact line_iff.mpr (good.imp fun _ a => a.1)
  · exact (reads_iff h ord).mpr good

theorem obstruction (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r) :
    ∃ (α : Type) (C : α → E) (S : Finset α) (Q : α → α → Prop),
      S.card = 4*d-4 ∧ Apart C r S ∧ Total S Q ∧ ¬ Transversal C r S ∧
      ∀ t ⊆ S, t.card ≤ 2*d-2 → Reads C r t Q := by
  classical
  obtain ⟨C,n,apart,miss,del⟩ :=
    sharpFamily (m := d-2) (show finrank ℝ E = d-2+2 by omega) (by omega) hr
  let S : Finset (Label (d-2)) := univ
  have size : S.card = 4*d-4 := by unfold S; omega
  have sep := (apart_iff hr).mp apart
  obtain ⟨Q,sym,good⟩ := boundaryRows d hd3 sep size.ge (fun i _ => line_iff.mp (del i).weak)
  let T := fun i j => i ≠ j ∧ Q i j
  have tot : Total S T := by
    refine ⟨fun i _ e => e.1 rfl,fun i _ j _ ne => ?_,?_⟩
    · exact (and_iff_right ne).trans ((sym i j ne).trans (not_congr (and_iff_right ne.symm)).symm)
    intro i hi j hj k hk ij jk
    have ik : i ≠ k := by
      rintro rfl
      exact (sym i j ij.1).mp ij.2 jk.2
    have sz : ({i,j,k} : Finset _).card ≤ 2*d-2 := by
      have h₁ := card_insert_le i ({j,k} : Finset _)
      have h₂ := card_insert_le j ({k} : Finset _)
      rw [card_singleton] at h₂
      omega
    obtain ⟨L,_,cmp⟩ := good {i,j,k} (subset_univ _) sz
    exact ⟨ik,(cmp i (by simp) k (by simp) ik).mpr (lt_trans
      ((cmp i (by simp) j (by simp) ij.1).mp ij.2)
      ((cmp j (by simp) k (by simp) jk.1).mp jk.2))⟩
  refine ⟨_,C,S,T,size,apart,tot,miss,?_⟩
  intro t sub sz
  obtain ⟨L,f,g⟩ := good t sub sz
  exact (reads_iff (sep.sub sub) (restrictOrder tot sub)).mpr
    ⟨L,f,fun i hi j hj ne => (and_iff_right ne).trans (g i hi j hj ne)⟩

theorem threshold (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r)
    (k : ℕ) (keep : Bool) : Test E r k keep ↔ 2*d-1 ≤ k := by
  refine ⟨fun h => ?_,fun hk => sufficient d hd hd3 hr k hk keep⟩
  by_contra! small
  obtain ⟨α,C,S,Q,_,sep,ord,bad,ok⟩ := obstruction d hd hd3 hr
  have a := h α C S Q sep ord (fun t sub sz => ok t sub (by omega))
  apply bad
  cases keep
  · exact a
  · obtain ⟨o,v,u,f,_⟩ := (show Reads C r S Q from a)
    exact ⟨o,v,norm_ne_zero_iff.mp (by simp [u]),f⟩
#print Total
#print Reads
#print Test
#check @obstruction
#check @threshold
#print axioms reads_iff
#print axioms obstruction
#print axioms sufficient
#print axioms threshold
end OrderAudit

