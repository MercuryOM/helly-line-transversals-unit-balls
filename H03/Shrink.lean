import Motion
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology
set_option maxHeartbeats 900000
variable {P : Four → E} {r : ℝ} {L M : Axis E} {σ : Equiv.Perm Four}

def Both (P : Four → E) (r : ℝ) (σ : Equiv.Perm Four) :=
  Family P r ∧ (∃ L, Legal P r L) ∧ (∃ M, Legal (P ∘ σ) r M) ∧
  ¬ InteriorLine P r ∧ ¬ InteriorLine (P ∘ σ) r

def move (P : Four → E) (L : Axis E) (t : ℝ) (i : Four) :=
  L.atT (L.t (P i)) + t • L.w (P i)

theorem move_t (P : Four → E) (L : Axis E) (t : ℝ) (i : Four) :
    L.t (move P L t i) = L.t (P i) := by
  rw [← sub_eq_zero,L.sub_t,show move P L t i-P i = (t-1) • L.w (P i) by
    unfold move Axis.w; module,real_inner_smul_right,L.perp,mul_zero]

theorem move_legal (h : Legal P r L) {t : ℝ} (ht : 0 ≤ t) : Legal (move P L t) (t*r) L := by
  refine ⟨fun i => ?_,fun {i j} ij => ?_⟩
  · unfold Axis.Hit Axis.w; rw [move_t]
    rw [show move P L t i - L.atT (L.t (P i)) = t • L.w (P i) by unfold move; abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (h.1 i) ht
  · simp only [Function.comp_apply,move_t]; exact h.2 ij

theorem move_sep (h : Family P r) (le : Legal P r L) (t : ℝ) (ht : 0 ≤ t) (lt : t < 1)
    (i j : Four) (ij : i ≠ j) : 2*(t*r) < dist (move P L t i) (move P L t j) := by
  have k := (sq_le_sq₀ (mul_nonneg zero_le_two h.1.le) dist_nonneg).mpr (h.2 i j ij)
  rw [L.split] at k
  have m (i : Four) : L.w (move P L t i) = t • L.w (P i) := by
    unfold Axis.w; rw [move_t]; unfold move Axis.w; abel
  apply (sq_lt_sq₀ (mul_nonneg zero_le_two (mul_nonneg ht h.1.le)) dist_nonneg).mp
  rw [L.split,m,m,move_t,move_t,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have diff : L.t (P i) ≠ L.t (P j) := le.2.injective.ne ij
  have tl : 0 < 1-t^2 := by nlinarith
  linarith only [mul_pos tl (sq_pos_of_ne_zero (sub_ne_zero.mpr diff)),mul_le_mul_of_nonneg_left k (sq_nonneg t)]

theorem move_sub (le : Legal P r L) {t : ℝ} (lt : t ≤ 1)
    (op : InteriorLine (move P L t) (t*r)) : InteriorLine P r := by
  obtain ⟨o,v,s,mono,pts⟩ := op
  refine ⟨o,v,s,mono,fun i => ?_⟩
  have k : ‖P i-move P L t i‖ ≤ (1-t)*r := by
    rw [show P i-move P L t i = (1-t) • L.w (P i) by unfold move Axis.w; module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr lt)]
    exact mul_le_mul_of_nonneg_left (le.1 i) (sub_nonneg.mpr lt)
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (move P L t i) _) (by linarith [pts i])

theorem lock [FiniteDimensional ℝ E] (d : Different σ) (h : Family P r)
    (le : Legal P r L) (me : Legal (P ∘ σ) r M) (crit : ¬InteriorLine P r) :
    ∃ (Q : Four → E) (R : ℝ), Both Q R σ := by
  have hc : Continuous (move P L) := by unfold move; fun_prop
  have h1 : move P L 1 = P := by funext i; unfold move Axis.w; rw [one_smul]; abel
  obtain ⟨u,up,hi,fam,l,m,min⟩ := min_both d _ hc h1 h le me (move_sep h le)
  refine ⟨_,_,fam,l,m,fun op => crit (move_sub le hi op),?_⟩
  intro op
  have ev := persist (C := fun t => move P L t ∘ σ) (by unfold Function.comp; fun_prop) op
  obtain ⟨t,bad,lt,hp,ok⟩ := (min.and (Filter.Eventually.and
    (show ∀ᶠ t in 𝓝[<] u, t < u from self_mem_nhdsWithin)
    (((eventually_gt_nhds up).and ev).filter_mono nhdsWithin_le_nhds))).exists
  have t1 := lt.trans_le hi
  have tr : t*r ≤ r := mul_le_of_le_one_left h.1.le t1.le
  have ft : Family (move P L t) (t*r) :=
    ⟨mul_pos hp h.1,fun i j ij => (move_sep h le t hp.le t1 i j ij).le⟩
  exact bad ⟨feasible_of_legal (move_legal le hp.le) tr,feasible_of_interior (ft.perm σ) tr ok⟩

theorem shrink [FiniteDimensional ℝ E] (d : Different σ) (di : Different σ.symm)
    (h : Family P r) (le : Legal P r L) (me : Legal (P ∘ σ) r M) : ∃ (Q : Four → E) (R : ℝ), Both Q R σ := by
  have sep (t : ℝ) (_ : 0 ≤ t) (lt : t < 1) (i j : Four) (ne : i ≠ j) :
      2*(t*r) < dist (P i) (P j) := by
    linarith [mul_lt_mul_of_pos_right lt h.1,h.2 i j ne]
  obtain ⟨u,up,hi,fam,⟨K,k⟩,⟨N,n⟩,min⟩ :=
    min_both d (fun _ => P) continuous_const rfl h le me sep
  by_cases a : InteriorLine P (u*r)
  · have b : ¬ InteriorLine (P ∘ σ) (u*r) := by
      intro b
      obtain ⟨t,bad,lt,hp,aa,bb⟩ := (min.and (Filter.Eventually.and
        (show ∀ᶠ t in 𝓝[<] u, t < u from self_mem_nhdsWithin)
        (((eventually_gt_nhds up).and ((persist (C := fun _ => P) continuous_const a).and
          (persist (C := fun _ => P ∘ σ) continuous_const b))).filter_mono nhdsWithin_le_nhds))).exists
      have t1 := lt.trans_le hi
      have tr : t*r ≤ r := mul_le_of_le_one_left h.1.le t1.le
      have ft : Family P (t*r) := ⟨mul_pos hp h.1,fun i j ij => (sep t hp.le t1 i j ij).le⟩
      exact bad ⟨feasible_of_interior ft tr aa,feasible_of_interior (ft.perm σ) tr bb⟩
    have rs : (P ∘ σ) ∘ σ.symm = P := by ext; simp
    obtain ⟨Q,R,f,l,m,ca,cb⟩ := lock di (fam.perm σ) n (M := K) (by rwa [rs]) b
    refine ⟨Q ∘ σ.symm,R,f.perm _,m,?_,cb,?_⟩
    · simpa [Function.comp_def] using l
    · simpa [Function.comp_def] using ca
  · exact lock d fam k n a
#print axioms shrink
end FourBalls
