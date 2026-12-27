import MainFour
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {P : ι → E} {r : ℝ} {L M N : Axis E} {a b c d : ι}
set_option maxHeartbeats 1200000

structure Inc (P : ι → E) (L : Axis E) (a b c d : ι) : Prop where
  ab : L.t (P a) < L.t (P b)
  bc : L.t (P b) < L.t (P c)
  cd : L.t (P c) < L.t (P d)

def Way (P : ι → E) (L : Axis E) (a b c d : ι) :=
  Inc P L a b c d ∨ Inc P L d c b a

theorem Trans.rev (h : Trans P r L) : Trans P r L.rev := by
  refine ⟨fun i => ?_,fun {i j} eq => h.2 ?_⟩
  · unfold Axis.Hit; rw [Axis.rev_w]; exact h.1 i
  · simpa only [Function.comp_apply,Axis.rev_t,neg_inj] using eq

theorem Way.flip (h : Way P L a b c d) : Way P L d c b a := Or.symm h

theorem Way.orient (w : Way P L a b c d) (h : Trans P r L) :
    ∃ K, Trans P r K ∧ Inc P K a b c d := by
  rcases w with w|w
  · exact ⟨_,h,w⟩
  · exact ⟨_,h.rev,by constructor <;> simp [w.cd,w.bc,w.ab]⟩

theorem Inc.list (h : Inc P L a b c d) :
    StrictMono (L.t ∘ P ∘ ![a,b,c,d] : Four → ℝ) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  · exact h.ab
  · exact h.bc
  · exact h.cd

theorem Inc.pair (h : Family P r) (t : Trans P r L) (i j : ι)
    (lt : L.t (P i) < L.t (P j)) : L.Pair r (P i) (P j) :=
  ⟨t.1 _,t.1 _,h.2 i j (by rintro rfl; exact lt_irrefl _ lt),lt⟩

theorem far (h : Family P r) (t : Trans P r L) (w : Way P L a b c d) :
    dist (P a) (P b) < dist (P a) (P d) ∧ dist (P b) (P c) < dist (P a) (P d) ∧
    dist (P c) (P d) < dist (P a) (P d) := by
  obtain ⟨K,k,u⟩ := w.orient t
  have p := Inc.pair h k _ _ u.ab
  have q := Inc.pair h k _ _ u.bc
  have s := Inc.pair h k _ _ u.cd
  have v := Axis.distance p q s
  have e := gap_nonneg h.1 p.2.2.1
  have f := gap_nonneg h.1 q.2.2.1
  have g := gap_nonneg h.1 s.2.2.1
  unfold gap at *
  refine ⟨?_,?_,?_⟩ <;> apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp <;> linarith

theorem bad [FiniteDimensional ℝ E] (h : Family P r) (t : Trans P r L) (s : Trans P r M)
    (w : Way P L a b c d) (v : Way P M a c d b) : False := by
  obtain ⟨K,k,u⟩ := w.orient t
  obtain ⟨J,j,x⟩ := v.orient s
  let F : Four → ι := ![a,b,c,d]
  have inj : Function.Injective F := by
    intro i j eq
    exact u.list.injective (congrArg (K.t ∘ P) eq)
  apply forbidden (P := P ∘ F) (r := r) (L := K) (M := J)
  · exact ⟨h.1,fun i j ij => h.2 _ _ (inj.ne ij)⟩
  · exact ⟨fun i => k.1 _,u.list⟩
  · refine ⟨fun i => j.1 _,Fin.strictMono_iff_lt_succ.mpr ?_⟩
    intro i
    fin_cases i
    · exact x.ab
    · exact x.bc
    · exact x.cd

theorem cross (h : Family P r) (t : Trans P r L) (s : Trans P r M)
    (w : Way P L a b c d) (v : Way P M b a d c) : False := by
  have k := (far h t w).2.1
  have j := (far h s v).2.1
  exact k.not_ge j.le

