import Opt
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {s : Finset ι} {P : ι → E} {r : ℝ} {L M : Axis E} {R : ι → ι → Prop}

theorem inward {w v : E} (hr : 0 < r) (hw : ‖w‖ ≤ r)
    (h : ‖w‖ = r → 0 < ⟪w,v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w-t • v‖ < r := by
  rcases hw.lt_or_eq with lt|eq
  · exact ((show ContinuousAt (fun t : ℝ => ‖w-t • v‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖v‖^2 < 2*⟪w,v⟫ :=
    ((show ContinuousAt (fun t : ℝ => t*‖v‖^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; linarith [h eq])).filter_mono nhdsWithin_le_nhds
  filter_upwards [pos,self_mem_nhdsWithin] with t ht h0
  apply (sq_lt_sq₀ (norm_nonneg _) hr.le).mp
  rw [norm_sub_sq_real,eq,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith [mul_lt_mul_of_pos_left ht (show 0 < t from h0)]

theorem improve {u p q : E} (h : Sep P r s) (l : RowOK P r R s L) (pos : 0 < ⟪u,L.v⟫)
    (hp : Push P r s L p q) (hq : 0 < ⟪gain L u,q⟫) :
    ∃ K, RowOK P r R s K ∧ ⟪u,L.v⟫ < ⟪u,K.v⟫ := by
  let v := fun t : ℝ => L.v+t • q
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ s, ‖L.w (P i)-t • (p+L.t (P i) • q)‖ < r :=
    s.eventually_all.mpr fun i hi => inward h.1 (l.1 i hi) (hp i hi)
  have ho : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ s, ∀ j ∈ s,
      L.t (P i) < L.t (P j) → 0 < ⟪v t,P j-P i⟫ := by
    refine s.eventually_all.mpr fun i _ => s.eventually_all.mpr fun j _ => ?_
    by_cases k : L.t (P i) < L.t (P j)
    · have d : ContinuousAt (fun t => ⟪v t,P j-P i⟫) 0 := by unfold v; fun_prop
      exact ((continuousAt_const.eventually_lt d (by simpa [v,← L.sub_t] using sub_pos.mpr k)).filter_mono
        nhdsWithin_le_nhds).mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (k e).elim
  have hg : ∀ᶠ t : ℝ in 𝓝[>] 0, t*(⟪u,L.v⟫*‖q‖^2) < 2*⟪gain L u,q⟫ :=
    ((show ContinuousAt (fun t : ℝ => t*(⟪u,L.v⟫*‖q‖^2)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ho,hg,ht0⟩ := (ht.and (ho.and (hg.and self_mem_nhdsWithin))).exists
  change 0 < t at ht0
  have gt : ⟪u,L.v⟫*‖v t‖ < ⟪u,v t⟫ := by
    have k := mul_lt_mul_of_pos_left hg ht0
    rw [gain,inner_sub_left,real_inner_smul_left,real_inner_comm u L.v] at k
    have b := mul_nonneg pos.le (sq_nonneg (‖v t‖-1))
    have e := congrArg (fun x => ⟪u,L.v⟫*x) (norm_add_sq_real L.v (t • q))
    rw [L.unit,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at e
    unfold v at *
    rw [inner_add_right,real_inner_smul_right]
    linarith only [e,b,k]
  have ne : v t ≠ 0 := by intro e; simp [e] at gt
  have pn := norm_pos_iff.mpr ne
  let K : Axis E := ⟨L.o+t • p, ‖v t‖⁻¹ • v t,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pn),inv_mul_cancel₀ pn.ne']⟩
  have mono (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (lt : L.t (P i) < L.t (P j)) :
      K.t (P i) < K.t (P j) := by
    apply sub_pos.mp
    rw [K.sub_t,show K.v = ‖v t‖⁻¹ • v t from rfl,real_inner_smul_left]
    exact mul_pos (inv_pos.mpr pn) (ho i hi j hj lt)
  refine ⟨K,⟨fun i hi => ?_,fun i hi j hj ne => (l.2 i hi j hj ne).trans ?_⟩,?_⟩
  · apply Axis.hit_of_mem (a := L.t (P i)*‖v t‖)
    change dist (L.o+t • p+(L.t (P i)*‖v t‖) • ‖v t‖⁻¹ • v t) (P i) ≤ r
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ pn.ne',mul_one,dist_comm,dist_eq_norm,
      show P i - (L.o+t • p+L.t (P i) • v t) = L.w (P i)-t • (p+L.t (P i) • q) by
        unfold v Axis.w Axis.atT; module]
    exact (ht i hi).le
  · exact ⟨mono i hi j hj,fun e => (l.1.ne h hi hj ne).lt_or_gt.resolve_right
      (fun k => e.not_gt (mono j hj i hi k))⟩
  · change _ < ⟪u,‖v t‖⁻¹ • v t⟫
    rw [real_inner_smul_right,← div_eq_inv_mul]
    exact (lt_div_iff₀ pn).mpr gt

