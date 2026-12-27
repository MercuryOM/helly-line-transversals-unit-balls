import Support
import Mathlib.Analysis.Convex.StdSimplex
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology
set_option maxHeartbeats 900000
variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem slope {A B : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ t*(A+t*B)) : 0 ≤ A := by
  by_contra! ha
  have u : ∀ᶠ t : ℝ in 𝓝[>] 0, A+t*B < 0 :=
    (show ContinuousAt (fun t => A+t*B) (0:ℝ) by fun_prop).eventually_lt
      continuousAt_const (by simpa using ha) |>.filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,lt,neg⟩ := (Filter.Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and u)).exists
  exact (h t ht lt).not_gt (mul_neg_of_pos_of_neg ht neg)

private theorem derivative (p q a b : E) (r : ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → ‖p‖^2+‖q‖^2+r ≤
      ‖(1-t) • p+t • a‖^2+‖(1-t) • q+t • b‖^2+(1-t)*r) :
    0 ≤ 2*(⟪p,a⟫+⟪q,b⟫) - (2*‖p‖^2+2*‖q‖^2+r) := by
  apply slope (B := ‖a-p‖^2+‖b-q‖^2)
  intro t ht lt
  specialize h t ht lt
  rw [show (1-t) • p+t • a = p+t • (a-p) by module,
      show (1-t) • q+t • b = q+t • (b-q) by module,norm_add_sq_real,norm_add_sq_real q,
      real_inner_smul_right,real_inner_smul_right,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,norm_smul,norm_smul,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs] at h
  linarith

omit [Nonempty ι] in
private theorem mix (f : ι → E) (w : ι → ℝ) (t : ℝ) (i : ι) [DecidableEq ι] :
    (∑ j, ((1-t) • w+t • (Pi.single i 1 : ι → ℝ)) j • f j) =
      (1-t) • (∑ j, w j • f j)+t • f i := by
  simp [Pi.single_apply,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul,ite_smul]

theorem alternative (w : ι → E) (s : ι → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1/2)
    (no : ∀ p q : E, ¬ ∀ i, ‖w i‖ = 1/2 → 0 < ⟪w i,p+s i • q⟫) :
    ∃ f : ι → ℝ, (∀ i, Active (w i) (f i)) ∧ (∑ i, f i) = 1 ∧
      (∑ i, f i • w i) = 0 ∧ (∑ i, (s i*f i) • w i) = 0 := by
  classical
  let P := fun f : ι → ℝ => ∑ i, f i • w i
  let Q := fun f : ι → ℝ => ∑ i, f i • (s i • w i)
  let R := fun f : ι → ℝ => ∑ i, f i • (1/2-‖w i‖)
  let F := fun f => ‖P f‖^2+‖Q f‖^2+R f
  obtain ⟨f,hf,hmin⟩ := (isCompact_stdSimplex ℝ ι).exists_isMinOn
    ⟨_,single_mem_stdSimplex ℝ (Classical.arbitrary ι)⟩
    (show ContinuousOn F _ by unfold F P Q R; fun_prop)
  have h₀ (i : ι) : 0 ≤ f i • (1/2-‖w i‖) := mul_nonneg (hf.1 _) (sub_nonneg.mpr (hw i))
  have hr : 0 ≤ R f := Finset.sum_nonneg (fun i _ => h₀ i)
  have non : 2*‖P f‖^2+2*‖Q f‖^2+R f ≤ 0 := by
    by_contra! pos
    apply no (P f) (Q f)
    intro i hi
    have h := derivative (P f) (Q f) (w i) (s i • w i) (R f) (by
      intro t ht lt
      have k := hmin ((convex_stdSimplex ℝ ι) hf (single_mem_stdSimplex ℝ i)
        (sub_nonneg.mpr lt.le) ht.le (sub_add_cancel 1 t))
      change F f ≤ F ((1-t) • f+t • (Pi.single i 1 : ι → ℝ)) at k
      unfold F P Q R at k
      rw [mix,mix,mix,hi,sub_self,smul_zero,add_zero,smul_eq_mul] at k
      exact k)
    rw [inner_add_right,real_inner_smul_right,real_inner_comm _ (w i),real_inner_comm _ (w i)]
    rw [real_inner_smul_right] at h
    linarith
  refine ⟨f,fun i => ⟨hf.1 i,fun hp => ?_⟩,hf.2,?_,?_⟩
  · have k : f i • (1/2-‖w i‖) ≤ R f := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i)
    by_contra ne
    change f i * _ ≤ _ at k
    linarith [sq_nonneg ‖P f‖,sq_nonneg ‖Q f‖,mul_pos hp (sub_pos.mpr ((hw i).lt_of_ne ne))]
  · change P f = 0
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖Q f‖]
  · have z : Q f = 0 := by apply norm_eq_zero.mp; nlinarith [sq_nonneg ‖P f‖]
    unfold Q at z
    simpa only [smul_smul,mul_comm] using z


private theorem improve {w v : E} (hw : ‖w‖ ≤ 1/2)
    (h : ‖w‖ = 1/2 → 0 < ⟪w,v⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖w-t • v‖ < 1/2 := by
  rcases hw.lt_or_eq with lt|eq
  · exact ((show ContinuousAt (fun t : ℝ => ‖w-t • v‖) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖v‖^2 < 2*⟪w,v⟫ :=
    ((show ContinuousAt (fun t : ℝ => t*‖v‖^2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; linarith [h eq])).filter_mono nhdsWithin_le_nhds
  filter_upwards [pos,self_mem_nhdsWithin] with t ht h0
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [norm_sub_sq_real,eq,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith [mul_lt_mul_of_pos_left ht (show 0 < t from h0)]

abbrev Four := Fin 4
def InteriorLine (P : Four → E) (r : ℝ) := ∃ (o v : E) (t : Four → ℝ), StrictMono t ∧
    ∀ i, ‖P i - (o + t i • v)‖ < r
def Legal (P : Four → E) (r : ℝ) (L : Axis E) :=
  (∀ i, L.Hit r (P i)) ∧ StrictMono (L.t ∘ P)

theorem critical {P : Four → E} {L : Axis E} (le : Legal P (1/2) L)
    (hc : ¬InteriorLine P (1/2)) :
    Cases (L.w (P 0)) (L.w (P 1)) (L.w (P 2)) (L.w (P 3)) := by
  have no : ∀ p q : E, ¬ ∀ i, ‖L.w (P i)‖ = 1/2 → 0 < ⟪L.w (P i),p+L.t (P i) • q⟫ := by
    intro p q h
    obtain ⟨t,ht⟩ := (eventually_all.mpr (fun i => improve (le.1 i) (h i))).exists
    apply hc
    refine ⟨L.o+t • p,L.v+t • q,L.t ∘ P,le.2,fun i => ?_⟩
    rw [show P i - (L.o+t • p+(L.t ∘ P) i • (L.v+t • q)) =
      L.w (P i)-t • (p+L.t (P i) • q) by unfold Axis.w Axis.atT; simp only [Function.comp_apply]; module]
    exact ht i
  obtain ⟨f,act,s,e,m⟩ := alternative (L.w ∘ P) (L.t ∘ P) le.1 no
  rw [Fin.sum_univ_four] at s e m
  exact classify (le.2 (show (0:Four) < 1 by decide)) (le.2 (show (1:Four) < 2 by decide))
    (le.2 (show (2:Four) < 3 by decide)) ⟨_,_,_,_,act 0,act 1,act 2,act 3,s,e,m⟩

#print axioms critical
end FourBalls
