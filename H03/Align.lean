import Twice
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

theorem Fits.rev (h : Fits P r s L) : Fits P r s L.rev := by
  intro i hi
  unfold Axis.Hit; rw [Axis.rev_w]; exact h i hi

variable [DecidableEq ι] [FiniteDimensional ℝ E]

theorem agreeMost (h : Sep P r s) (l : Fits P r s L) (m : Fits P r s M)
    (dot : 0 ≤ ⟪L.v,M.v⟫) (size : 4 ≤ s.card) :
    ∃ i, ∀ a ∈ s.erase i, ∀ b ∈ s.erase i, a ≠ b → Match P L M a b := by
  by_cases all : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Match P L M a b
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    exact ⟨i,fun a ha b hb => all a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
  push Not at all
  obtain ⟨a,ha,b,hb,_,e⟩ := all
  refine ⟨a,fun i hi j hj _ => ?_⟩
  by_contra f
  have g := clash h l m dot size ha hb (mem_of_mem_erase hi) (mem_of_mem_erase hj) e f
  obtain ⟨x,_⟩ := mem_erase.mp hi
  obtain ⟨y,_⟩ := mem_erase.mp hj
  grind

theorem triangle {N : Axis E} (h : Sep P r s) (l : Fits P r s L) (m : Fits P r s M)
    (n : Fits P r s N) (a : 0 ≤ ⟪L.v,M.v⟫) (b : 0 ≤ ⟪L.v,N.v⟫) (size : 5 ≤ s.card) :
    0 < ⟪M.v,N.v⟫ := by
  obtain ⟨i,x⟩ := agreeMost h l m a (by omega)
  obtain ⟨j,y⟩ := agreeMost h l n b (by omega)
  let t := (s.erase i).erase j
  have u : t ⊆ s.erase i := erase_subset _ _
  have w : t ⊆ s.erase j := by unfold t; rw [erase_right_comm]; exact erase_subset _ _
  have z : t ⊆ s := u.trans (erase_subset _ _)
  apply near (R := fun a b => L.t (P a) < L.t (P b)) (h.sub z)
    ⟨m.sub z,fun a ha b hb => x a (u ha) b (u hb)⟩
    ⟨n.sub z,fun a ha b hb => y a (w ha) b (w hb)⟩
  have g : s.card-1 ≤ (s.erase i).card := card_sub_one_le_card_erase
  have f : (s.erase i).card-1 ≤ t.card := card_sub_one_le_card_erase
  omega

theorem alignedRows (h : Sep P r s) (size : 8 ≤ s.card)
    (hyp : ∀ i ∈ s, ∃ L, Fits P r (s.erase i) L) :
    ∃ W : ι → Axis E, (∀ i ∈ s, Fits P r (s.erase i) (W i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, 0 ≤ ⟪(W i).v,(W j).v⟫ := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨L,l⟩ := hyp a ha
  have : Nonempty (Axis E) := ⟨L⟩
  have sel (i : ι) (hi : i ∈ s) : ∃ M, Fits P r (s.erase i) M ∧ 0 ≤ ⟪L.v,M.v⟫ := by
    obtain ⟨M,m⟩ := hyp i hi
    rcases le_total 0 ⟪L.v,M.v⟫ with g|g
    · exact ⟨M,m,g⟩
    exact ⟨M.rev,m.rev,by change 0 ≤ ⟪L.v,-M.v⟫; rw [inner_neg_right]; linarith⟩
  choose! W ok dot using sel
  refine ⟨W,ok,fun i hi j hj => ?_⟩
  let t := ((s.erase a).erase i).erase j
  have u : t ⊆ s.erase a := (erase_subset _ _).trans (erase_subset _ _)
  have v : t ⊆ s.erase i := (erase_subset _ _).trans (by rw [erase_right_comm]; exact erase_subset _ _)
  have w : t ⊆ s.erase j := by intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_of_mem_erase (u hx)⟩
  have g : (s.erase a).card-1 ≤ ((s.erase a).erase i).card := card_sub_one_le_card_erase
  have f : ((s.erase a).erase i).card-1 ≤ t.card := card_sub_one_le_card_erase
  rw [card_erase_of_mem ha] at g
  exact (triangle (h.sub (u.trans (erase_subset _ _))) (l.sub u) ((ok i hi).sub v) ((ok j hj).sub w)
    (dot i hi) (dot j hj) (by omega)).le

