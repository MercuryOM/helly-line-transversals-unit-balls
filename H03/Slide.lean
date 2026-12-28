import Frame
noncomputable section
open scoped RealInnerProductSpace
open Real FourBalls Filter Topology Finset
namespace HB
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E}

def Sep (P : ι → E) (r : ℝ) (s : Finset ι) := 0 < r ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*r < dist (P i) (P j)
def Fits (P : ι → E) (r : ℝ) (s : Finset ι) (L : Axis E) := ∀ i ∈ s, L.Hit r (P i)
def Push (P : ι → E) (r : ℝ) (s : Finset ι) (L : Axis E) (p q : E) :=
  ∀ i ∈ s, ‖L.w (P i)‖ = r → 0 < ⟪L.w (P i),p + L.t (P i) • q⟫

omit [InnerProductSpace ℝ E] in
theorem Sep.sub {u : Finset ι} (h : Sep P r s) (k : u ⊆ s) : Sep P r u :=
  ⟨h.1, fun i hi j hj => h.2 i (k hi) j (k hj)⟩
theorem Fits.sub {u : Finset ι} (h : Fits P r s L) (k : u ⊆ s) : Fits P r u L :=
  fun i hi => h i (k hi)

theorem betweenCuts (A B : Finset ι) (c : ι → ℝ) (h : ∀ i ∈ A, ∀ j ∈ B, c i < c j) :
    ∃ t : ℝ, (∀ i ∈ A, c i < t) ∧ (∀ j ∈ B, t < c j) := by
  by_cases a : A.Nonempty
  · obtain ⟨i,hi,e⟩ := A.exists_max_image c a
    by_cases b : B.Nonempty
    · obtain ⟨j,hj,f⟩ := B.exists_min_image c b
      obtain ⟨t,p,q⟩ := exists_between (h i hi j hj)
      exact ⟨t,fun x hx => (e x hx).trans_lt p, fun y hy => q.trans_le (f y hy)⟩
    · exact ⟨c i+1,fun x hx => by linarith [e x hx],fun j hj => (b ⟨_,hj⟩).elim⟩
  by_cases b : B.Nonempty
  · obtain ⟨j,hj,f⟩ := B.exists_min_image c b
    exact ⟨c j-1,fun i hi => (a ⟨_,hi⟩).elim,fun y hy => by linarith [f y hy]⟩
  exact ⟨0,fun i hi => (a ⟨_,hi⟩).elim,fun j hj => (b ⟨_,hj⟩).elim⟩

theorem perturb {p q : E} (h : Sep P r s)
    (ord : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → L.t (P i) ≠ L.t (P j))
    (z : ℝ) (weak : ∀ i ∈ s, ‖L.w (P i)‖ = r →
      0 < ⟪L.w (P i),p + L.t (P i) • q⟫ ∨ L.t (P i) = z ∧ 0 ≤ ⟪L.w (P i),p + L.t (P i) • q⟫) :
    ∃ u, Push P r s L u q := by
  classical
  by_cases b : ∃ i ∈ s, L.t (P i) = z
  · obtain ⟨j,hj,eq⟩ := b
    have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ s, ‖L.w (P i)‖ = r →
        0 < ⟪L.w (P i),p + t • L.w (P j) + L.t (P i) • q⟫ := by
      apply (s.eventually_all).mpr
      intro i hi
      by_cases hit : ‖L.w (P i)‖ = r
      · rcases weak i hi hit with e|e
        · have d : ContinuousAt (fun t : ℝ => ⟪L.w (P i),p + t • L.w (P j) + L.t (P i) • q⟫) 0 := by fun_prop
          exact ((continuousAt_const.eventually_lt d (by simpa using e)).filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
        have ij : i = j := by by_contra ne; exact ord i hi j hj ne (e.1.trans eq.symm)
        subst j
        -- The exceptional index needs a nonnegative initial value.
        filter_upwards [self_mem_nhdsWithin] with t ht _
        rw [add_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hit]
        exact add_pos_of_nonneg_of_pos e.2 (mul_pos ht (sq_pos_of_pos h.1))
      exact Eventually.of_forall fun _ k => (hit k).elim
    obtain ⟨t,ht⟩ := ev.exists
    exact ⟨_,ht⟩
  exact ⟨p,fun i hi hit => (weak i hi hit).resolve_right (fun w => b ⟨i,hi,w.1⟩)⟩

theorem Frame.slide (F : Frame L M) (h : Sep P r s) (m : Fits P r s M)
    (ord : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < (L.t (P i)-L.t (P j))*(M.t (P i)-M.t (P j))) :
    ∃ p, Push P r s L p (F.θ • F.e) := by
  classical
  let A := s.filter (fun i => ‖L.w (P i)‖ = r ∧ 0 < F.x (P i))
  let B := s.filter (fun i => ‖L.w (P i)‖ = r ∧ F.x (P i) < 0)
  obtain ⟨t,lo,hi⟩ := betweenCuts A B (fun i => F.cut (P i)) (by
    intro i hi j hj
    obtain ⟨si,ai,pi⟩ := mem_filter.mp hi
    obtain ⟨sj,aj,pj⟩ := mem_filter.mp hj
    have ne : i ≠ j := by rintro rfl; linarith
    exact F.pair h.1 ai aj (m i si) (m j sj) (h.2 i si j sj ne) (ord i si j sj ne) pi pj)
  have sp := sin_pos_of_pos_of_lt_pi F.lo (by linarith [F.hi,F.lo])
  apply perturb (p := F.p+t • F.e) h
    (fun i hi j hj ne => sub_ne_zero.mp (left_ne_zero_of_mul (ord i hi j hj ne).ne'))
    (-⟪F.f,M.o-L.o⟫/sin F.θ)
  intro i si ai
  have eq : ⟪L.w (P i),F.p+t • F.e+L.t (P i) • F.θ • F.e⟫ =
      ⟪F.y (P i),F.p⟫+(t+L.t (P i)*F.θ)*F.x (P i) := by
    unfold Frame.y Frame.x
    rw [inner_add_right,inner_add_right,inner_sub_left,real_inner_smul_left,F.ortp.1,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm F.e]
    ring
  rw [eq]
  rcases lt_trichotomy (F.x (P i)) 0 with neg|zero|pos
  · have e := hi i (mem_filter.mpr ⟨si,ai,neg⟩)
    unfold Frame.cut at e
    left
    have k : ⟪F.y (P i),F.p⟫ / F.x (P i) < -F.θ*L.t (P i)-t := by linarith
    linarith [(div_lt_iff_of_neg neg).mp k]
  · have a := F.slice ai (m i si)
    rw [zero] at a ⊢
    by_cases b : 0 < ⟪F.y (P i),F.p⟫
    · left; linarith
    have k : F.X (P i) = 0 := by nlinarith [sq_nonneg ‖F.p‖]
    unfold Frame.X at k
    rw [zero] at k
    right
    exact ⟨(eq_div_iff sp.ne').mpr (by linarith), by nlinarith [sq_nonneg ‖F.p‖]⟩
  · have e := lo i (mem_filter.mpr ⟨si,ai,pos⟩)
    unfold Frame.cut at e
    left; field_simp at e; nlinarith
