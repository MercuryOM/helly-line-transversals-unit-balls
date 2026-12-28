import Ordered
import Enumerate
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

def Match (P : ι → E) (L M : Axis E) (i j : ι) :=
  (L.t (P i) < L.t (P j) ↔ M.t (P i) < M.t (P j))

def Almost (P : ι → E) (L M : Axis E) (s : Finset ι) :=
  ∃ a b : ι, ∀ i ∈ s, ∀ j ∈ s, Match P L M i j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a)

variable [DecidableEq ι] [FiniteDimensional ℝ E]
theorem sorted (h : Family P r) (l : Trans P r L) (m : Trans P r M) (dot : 0 ≤ ⟪L.v,M.v⟫)
    {a b c d : ι} (u : Inc P L a b c d) : Almost P L M {a,b,c,d} := by
  have ab := u.ab
  have bc := u.bc
  have cd := u.cd
  have ac := ab.trans bc
  have bd := bc.trans cd
  have ad := ac.trans cd
  have neq {x y : ι} (k : L.t (P x) < L.t (P y)) : x ≠ y :=
    fun e => k.ne (congrArg (L.t ∘ P) e)
  have no {x y z : ι} (p : L.t (P x) < L.t (P y)) (q : L.t (P y) < L.t (P z))
      (v : M.t (P y) < M.t (P x)) (w : M.t (P z) < M.t (P y)) : False := by
    have g := nearTriple (Inc.pair h l x y p) (Inc.pair h l y z q)
      (Inc.pair h m.rev x y (by simpa using v)) (Inc.pair h m.rev y z (by simpa using w))
    change 0 < ⟪L.v,-M.v⟫ at g
    rw [inner_neg_right] at g
    linarith
  rcases neighbors h l m (.inl u) (neq ab) (neq ac) (neq ad) (neq bc) (neq bd) (neq cd)
    with (v|v)|(v|v)|(v|v)|(v|v)
  · have p := v.ab.trans v.bc
    have q := v.bc.trans v.cd
    have z := p.trans v.cd
    refine ⟨a,b,?_⟩
    simp only [mem_insert,mem_singleton,Match]
    intro i hi j hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      simp [ab,bc,cd,ac,bd,ad,v.ab,v.bc,v.cd,p,q,z,ab.not_gt,bc.not_gt,cd.not_gt,ac.not_gt,bd.not_gt,
        ad.not_gt,v.ab.not_gt,v.bc.not_gt,v.cd.not_gt,p.not_gt,q.not_gt,z.not_gt]
  · exact (no ab bc v.cd v.bc).elim
  · have p := v.ab.trans v.bc
    have q := v.bc.trans v.cd
    have z := p.trans v.cd
    refine ⟨c,d,?_⟩
    simp only [mem_insert,mem_singleton,Match]
    intro i hi j hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      simp [ab,bc,cd,ac,bd,ad,v.ab,v.bc,v.cd,p,q,z,ab.not_gt,bc.not_gt,cd.not_gt,ac.not_gt,bd.not_gt,
        ad.not_gt,v.ab.not_gt,v.bc.not_gt,v.cd.not_gt,p.not_gt,q.not_gt,z.not_gt]
  · exact (no ab bc v.cd (v.ab.trans v.bc)).elim
  · have p := v.ab.trans v.bc
    have q := v.bc.trans v.cd
    have z := p.trans v.cd
    refine ⟨b,c,?_⟩
    simp only [mem_insert,mem_singleton,Match]
    intro i hi j hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      simp [ab,bc,cd,ac,bd,ad,v.ab,v.bc,v.cd,p,q,z,ab.not_gt,bc.not_gt,cd.not_gt,ac.not_gt,bd.not_gt,
        ad.not_gt,v.ab.not_gt,v.bc.not_gt,v.cd.not_gt,p.not_gt,q.not_gt,z.not_gt]
  · exact (no ab bd (v.bc.trans v.cd) v.ab).elim
  · have p := v.ab.trans v.bc
    have q := v.bc.trans v.cd
    have z := p.trans v.cd
    refine ⟨a,b,?_⟩
    simp only [mem_insert,mem_singleton,Match]
    intro i hi j hj
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      simp [ab,bc,cd,ac,bd,ad,v.ab,v.bc,v.cd,p,q,z,ab.not_gt,bc.not_gt,cd.not_gt,ac.not_gt,bd.not_gt,
        ad.not_gt,v.ab.not_gt,v.bc.not_gt,v.cd.not_gt,p.not_gt,q.not_gt,z.not_gt]
  · exact (no ac cd v.bc v.ab).elim
theorem onFour (h : Family P r) (l : Trans P r L) (m : Trans P r M) (dot : 0 ≤ ⟪L.v,M.v⟫)
    {S : Finset ι} (size : S.card = 4) : Almost P L M S := by
  have go {a b c d : ι} (w : Way P L a b c d) : Almost P L M {a,b,c,d} := by
    rcases w with v|v
    · exact sorted h l m dot v
    rw [show ({a,b,c,d} : Finset ι) = {d,c,b,a} by ext; simp; tauto]
    exact sorted h l m dot v
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp size
  rcases enumerate l ab ac ad bc bd cd with w|w|w|w|w|w|w|w|w|w|w|w
  · exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {a,b,d,c} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {a,c,b,d} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {b,a,c,d} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {a,d,c,b} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {b,a,d,c} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {b,d,a,c} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {c,b,a,d} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {a,c,d,b} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {a,d,b,c} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {c,a,b,d} by ext; simp; tauto]; exact go w
  · rw [show ({a,b,c,d} : Finset ι) = {b,c,a,d} by ext; simp; tauto]; exact go w

theorem clash (h : Sep P r s) (l : Fits P r s L) (m : Fits P r s M) (dot : 0 ≤ ⟪L.v,M.v⟫)
    (sz : 4 ≤ s.card) {i j k w : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hw : w ∈ s)
    (e : ¬ Match P L M i j) (f : ¬ Match P L M k w) : (i=k ∧ j=w) ∨ (i=w ∧ j=k) := by
  let Q : s → E := fun i => P i
  have H : Family Q r := ⟨h.1, fun a b ne => (h.2 a a.property b b.property (fun e => ne (Subtype.ext e))).le⟩
  have T (K : Axis E) (t : Fits P r s K) : Trans Q r K :=
    ⟨fun i => t i i.property, fun {a b} eq => Subtype.ext (by
      by_contra ne; exact t.ne h a.property b.property ne eq)⟩
  let A := (⟨i,hi⟩ : s)
  let B := (⟨j,hj⟩ : s)
  let C := (⟨k,hk⟩ : s)
  let D := (⟨w,hw⟩ : s)
  have bound : ({A,B,C,D} : Finset s).card ≤ 4 := by
    have x := card_insert_le A ({B,C,D} : Finset s)
    have y := card_insert_le B ({C,D} : Finset s)
    have z := card_insert_le C ({D} : Finset s)
    rw [card_singleton] at z
    omega
  obtain ⟨S,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ _) bound (by simpa using sz)
  obtain ⟨a,b,g⟩ := onFour H (T L l) (T M m) dot card
  have x := (g A (sub (by simp)) B (sub (by simp))).resolve_left e
  have y := (g C (sub (by simp)) D (sub (by simp))).resolve_left f
  suffices (A=C ∧ B=D) ∨ (A=D ∧ B=C) by simpa [A,B,C,D] using this
  grind
#print axioms clash
