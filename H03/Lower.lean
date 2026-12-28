import Pierce
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

def StrictDelete (P : Label m → E) (i : Label m) :=
  ∃ o v : E, v ≠ 0 ∧ ∀ j, j ≠ i → ∃ t : ℝ, dist (o + t • v) (P j) < 1
variable (B : Axes m E)
theorem deleteOuter (s : Bool) (i : RowId m) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, StrictDelete (centers B δ ε) (.inr (s,i)) := by
  obtain ⟨A,V,a,v,res⟩ := rescue B s i
  have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*‖A‖^2 < 2 :=
    ((show ContinuousAt (fun δ : ℝ => δ*‖A‖^2) 0 by fun_prop).eventually_lt continuousAt_const
      (by norm_num)).filter_mono nhdsWithin_le_nhds
  have slopes : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ u j, (u,j) ≠ (s,i) →
      0 < δ*(⟪Q B j,A⟫+level u j*⟪Q B j,V⟫)+(1-δ)*ht j-level u j*sign s*(1+δ) := by
    refine eventually_all.mpr fun u => eventually_all.mpr fun j => ?_
    by_cases ne : (u,j) ≠ (s,i)
    · exact (goodSlope B s u i j ne (res j)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (ne h).elim
  filter_upwards [small,slopes,self_mem_nhdsWithin] with δ sd g hd
  have hits : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j : Label m, j ≠ .inr (s,i) →
      ∃ t, dist (path B s δ ε A V t) (centers B δ ε j) < 1 := by
    apply eventually_all.mpr
    rintro (η|⟨u,j⟩)
    · exact (coreHit B s η a v hd sd).mono fun _ k _ => k
    by_cases ne : (u,j) ≠ (s,i)
    · exact (outerHit B s u j a v (g u j ne)).mono fun _ k _ => k
    exact Eventually.of_forall fun _ h => (ne (fun e => h (congrArg Sum.inr e))).elim
  filter_upwards [hits] with ε he
  refine ⟨ε • (δ • A),Z B + ε • tilt B s δ V,?_,he⟩
  intro eq
  have k := congrArg (fun w => ⟪Z B,w⟫) eq
  simp [tilt,inner_add_right,real_inner_smul_right,v.2] at k

theorem deleteCenter (η : Bool) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, StrictDelete (centers B δ ε) (.inl η) := by
  filter_upwards [(eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds] with δ hd
  let o := fun ε : ℝ => (ε * -sign η) • X B
  have hits : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s i, dist (o ε + level s i • Z B) (outer B δ ε s i) < 1 := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun i => ?_
    let y := (-sign η - (1-δ)*ht i) • X B
    have ny : 0 < ⟪normal B i,y⟫ := by
      rw [normal,real_inner_smul_left]
      apply mul_pos (inv_pos.mpr (np B i))
      unfold y
      rw [real_inner_smul_right,nx]
      have q : 0 < 1/2-δ := sub_pos.mpr hd
      have e : -sign η ≤ 1 := (neg_le_abs _).trans_eq (sign_abs _)
      nlinarith [ht_low i]
    filter_upwards [inward zero_lt_one (normal_unit B i).le (fun _ => ny)] with ε h
    rw [dist_comm,dist_eq_norm,show outer B δ ε s i-(o ε + level s i • Z B) =
      normal B i-ε • y by unfold o outer y; module]
    exact h
  filter_upwards [hits,self_mem_nhdsWithin,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with ε he h0 h1
  refine ⟨o ε,Z B,norm_ne_zero_iff.mp (by simp),?_⟩
  rintro (μ|⟨s,i⟩) ne
  · refine ⟨0,?_⟩
    have hp : 0 < ε := h0
    have e : -sign η = sign μ := by cases η <;> cases μ <;> simp [sign] at *
    rw [zero_smul,add_zero,dist_eq_norm,centers,core,show o ε = (ε * -sign η) • X B from rfl,e,← sub_smul,norm_smul,xn,mul_one,
      Real.norm_eq_abs,show ε*sign μ-sign μ*(1+ε^2/2) = sign μ*(ε-1-ε^2/2) by ring,abs_mul,sign_abs,one_mul,
      abs_lt]
    constructor <;> nlinarith
  exact ⟨_,he s i⟩

include B in
theorem lower [NeZero m] :
    ∃ P : Label m → E, Sep P 1 univ ∧ (¬ ∃ L, Fits P 1 univ L) ∧ ∀ i, StrictDelete P i := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0, StrictDelete (centers B δ ε) i := by
    apply eventually_all.mpr
    rintro (η|⟨s,i⟩)
    · exact deleteCenter B η
    exact deleteOuter B s i
  obtain ⟨δ,hδ,p⟩ := (h.and self_mem_nhdsWithin).exists
  have g : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, StrictDelete (centers B δ ε) i := eventually_all.mpr hδ
  obtain ⟨ε,hε,hp,ed⟩ := (g.and ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    ((eventually_lt_nhds (show 0 < δ from p)).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨centers B δ ε,separated B δ hp,excluded B hp ed,hε⟩
#print axioms lower
