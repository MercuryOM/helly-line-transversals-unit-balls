import Neighbors
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

theorem conflict [DecidableEq ι] (fit : Fits P r s L)
    (bad : ¬ ∃ L, RowOK P r R s L) {i j : ι} (ne : i ≠ j)
    (a : RowOK P r R (s.erase i) L) (b : RowOK P r R (s.erase j) L) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ((x=i ∧ y=j) ∨ (x=j ∧ y=i)) ∧
      ¬ (R x y ↔ L.t (P x) < L.t (P y)) := by
  by_contra! no
  refine bad ⟨L,fit,fun x hx y hy xy => ?_⟩
  by_cases u : x = i ∨ y = i
  · by_cases v : x = j ∨ y = j
    · exact no x hx y hy xy (by grind)
    exact b.2 _ (mem_erase.mpr ⟨fun k => v (.inl k),hx⟩) _ (mem_erase.mpr ⟨fun k => v (.inr k),hy⟩) xy
  exact a.2 _ (mem_erase.mpr ⟨fun k => u (.inl k),hx⟩) _ (mem_erase.mpr ⟨fun k => u (.inr k),hy⟩) xy

variable [FiniteDimensional ℝ E]
theorem orderedStep [DecidableEq ι] (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (h : Sep P r s) (big : 2*d ≤ s.card)
    (hyp : ∀ i ∈ s, ∃ L, RowOK P r R (s.erase i) L) : ∃ L, RowOK P r R s L := by
  by_contra bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨D,dd⟩ := hyp a ha
  obtain ⟨i,hi,j,hj,ij,_,L,l,li,lj⟩ := sweep d hd hd3 h big hyp bad D a ha dd
  obtain ⟨k,hk,w,hw,kw,no,M,m,mk,mw⟩ := sweep d hd hd3 h big hyp bad L i hi li
  have ki : k ≠ i := by rintro rfl; contradiction
  have kj : k ≠ j := by rintro rfl; contradiction
  have dot := near (h.sub (show (s.erase i).erase k ⊆ s from (erase_subset _ _).trans (erase_subset _ _)))
    (li.sub (erase_subset _ _)) (mk.sub (by rw [erase_right_comm]; exact erase_subset _ _))
    (by rw [card_erase_of_mem (mem_erase.mpr ⟨ki,hk⟩),card_erase_of_mem hi]; omega)
  obtain ⟨x,hx,y,hy,xy,ex,bx⟩ := conflict l bad ij li lj
  obtain ⟨z,hz,t,ht,zt,ez,bz⟩ := conflict m bad kw mk mw
  have e : ¬ Match P L M x y := by
    intro g
    exact bx ((mk.2 x (mem_erase.mpr ⟨by grind,hx⟩) y (mem_erase.mpr ⟨by grind,hy⟩) xy).trans g.symm)
  have f : ¬ Match P L M z t := by
    intro g
    apply bz
    by_cases wi : w = i
    · exact (lj.2 z (mem_erase.mpr ⟨by grind,hz⟩) t (mem_erase.mpr ⟨by grind,ht⟩) zt).trans g
    exact (li.2 z (mem_erase.mpr ⟨by grind,hz⟩) t (mem_erase.mpr ⟨by grind,ht⟩) zt).trans g
  have := clash h l m dot.le (by omega) hx hy hz ht e f
  grind

theorem orderedHelly (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (h : Sep P r s)
    (hyp : ∀ t ⊆ s, t.card ≤ 2*d-1 → ∃ L, RowOK P r R t L) : ∃ L, RowOK P r R s L := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases size : s.card ≤ 2*d-1
    · exact hyp s (Subset.refl _) size
    apply orderedStep d hd hd3 h (by omega)
    intro i hi
    exact ih _ (erase_ssubset hi) (h.sub (erase_subset _ _)) fun t ht => hyp t (ht.trans (erase_subset _ _))
#print axioms orderedHelly
