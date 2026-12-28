import Critical
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Filter Topology
set_option maxHeartbeats 900000
variable {P : Four → E} {r : ℝ} {L : Axis E}

theorem Axis.sub_t (L : Axis E) (a b : E) : L.t a-L.t b = ⟪L.v,a-b⟫ := by
  unfold t; rw [← inner_sub_right,sub_sub_sub_cancel_right]

theorem Legal.foot (h : Legal P r L) (i : Four) :
    ‖P i - (L.o + (L.t ∘ P) i • L.v)‖ ≤ r := h.1 i

theorem legal_of_points (h : Family P r) (o v : E) (t : Four → ℝ) (ht : StrictMono t)
    (hit : ∀ i, ‖P i - (o+t i • v)‖ < r) : ∃ L, Legal P r L := by
  have ne : v ≠ 0 := by
    intro e
    have h₀ := hit 0
    have h₁ := hit 1
    simp only [e,smul_zero,add_zero,← dist_eq_norm] at h₀ h₁
    linarith [h.2 0 1 (by decide),dist_triangle_right (P 0) (P 1) o]
  have vp := norm_pos_iff.mpr ne
  let M : Axis E := ⟨o,‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr vp),inv_mul_cancel₀ vp.ne']⟩
  have mem (i : Four) : t i * ‖v‖ ∈ M.Chord r (P i) := by
    change dist (o+(t i * ‖v‖) • ‖v‖⁻¹ • v) (P i) ≤ r
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ vp.ne',mul_one,dist_comm,dist_eq_norm]
    exact (hit i).le
  refine ⟨M,fun i => Axis.hit_of_mem (mem i),?_⟩
  intro i j ij
  change M.t (P i) < M.t (P j)
  have lt := mul_lt_mul_of_pos_right (ht ij) vp
  rcases lt_trichotomy (M.t (P i)) (M.t (P j)) with l|eq|g
  · exact l
  · have e₁ := Axis.coincident (h.2 i j ij.ne) eq (mem i) (Axis.hit_of_mem (mem j))
    have e₂ := Axis.coincident (h.2 j i ij.ne') eq.symm (mem j) (Axis.hit_of_mem (mem i))
    linarith
  · exact False.elim (lt.not_ge (Axis.ordered (h.2 j i ij.ne') g (mem j) (mem i)))

abbrev Params (E : Type*) [NormedAddCommGroup E] (R : ℝ) :=
  Metric.closedBall (0:E) R × Metric.sphere (0:E) 1

def positioned (P : Four → E) {R : ℝ} (x : Params E R) : Axis E :=
  ⟨P 0 + x.1.val,x.2.val,by simp [Metric.mem_sphere]⟩

def Feasible (P : Four → E) (r R : ℝ) :=
  ∃ x : Params E R, (∀ i, (positioned P x).Hit r (P i)) ∧ Monotone ((positioned P x).t ∘ P)

theorem feasible_of_legal {R : ℝ} (h : Legal P r L) (hr : r ≤ R) : Feasible P r R := by
  let x : Params E R := (⟨-L.w (P 0),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_neg]; exact (h.1 0).trans hr⟩,
    ⟨L.v,by rw [Metric.mem_sphere,dist_zero_right,L.unit]⟩)
  have eq : (positioned P x).o = L.o+L.t (P 0) • L.v := by
    change P 0 + -L.w (P 0) = _
    unfold Axis.w Axis.atT; abel
  have shift (i : Four) : (positioned P x).t (P i) = L.t (P i) - L.t (P 0) := by
    unfold Axis.t; rw [eq]; change ⟪L.v,_⟫ = _
    rw [← sub_sub,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,L.unit]
    unfold Axis.t; ring
  refine ⟨x,fun i => ?_,fun i j ij => ?_⟩
  · unfold Axis.Hit Axis.w Axis.atT
    rw [shift,eq,show (positioned P x).v = L.v from rfl,
      show L.o+L.t (P 0) • L.v + (L.t (P i)-L.t (P 0)) • L.v = L.atT (L.t (P i)) by
        unfold Axis.atT; module]
    exact h.1 i
  · simp only [Function.comp_apply,shift]
    exact sub_le_sub (h.2.monotone ij) le_rfl

theorem legal_of_feasible {R : ℝ} (h : Feasible P r R)
    (sep : ∀ i j, i ≠ j → 2*r < dist (P i) (P j)) : ∃ M, Legal P r M := by
  obtain ⟨x,hx,hm⟩ := h
  let M := positioned P x
  refine ⟨M,hx,fun i j ij => (hm ij.le).lt_of_ne ?_⟩
  intro eq
  change M.t (P i) = M.t (P j) at eq
  have k := M.split (P i) (P j)
  rw [eq,sub_self] at k
  have a := Axis.transverse (hx i) (hx j)
  have l := a.trans_lt (sep i j ij.ne)
  change ‖M.w (P i) - M.w (P j)‖ < _ at l
  linarith [(sq_lt_sq₀ (norm_nonneg _) dist_nonneg).mpr l]

theorem closed_feasible [FiniteDimensional ℝ E] (R : ℝ) (C : ℝ → Four → E) (r : ℝ → ℝ)
    (hc : Continuous C) (hr : Continuous r) :
    IsClosed {t | Feasible (C t) (r t) R} := by
  let : CompactSpace (Metric.closedBall (0:E) R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace (Metric.sphere (0:E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let M := fun z : ℝ × Params E R => positioned (C z.1) z.2
  let S : Set (ℝ × Params E R) := {z | (∀ i, (M z).Hit (r z.1) (C z.1 i)) ∧
    ∀ i j : Four, i ≤ j → (M z).t (C z.1 i) ≤ (M z).t (C z.1 j)}
  have eq : {t | Feasible (C t) (r t) R} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨x,h,m⟩; exact ⟨(t,x),⟨h,fun _ _ ij => m ij⟩,rfl⟩
    · rintro ⟨⟨t,x⟩,⟨h,m⟩,rfl⟩; exact ⟨x,h,fun {_ _} ij => m _ _ ij⟩
  rw [eq]
  apply isClosedMap_fst_of_compactSpace
  unfold S M Axis.Hit Axis.w Axis.atT Axis.t positioned
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop))


def Different (σ : Equiv.Perm Four) := σ 0 = 0 ∧ ∃ i j, i < j ∧ σ j < σ i

theorem incompatible_zero {σ : Equiv.Perm Four} (d : Different σ)
    (h : Legal P 0 L) {M : Axis E} (k : Legal (P ∘ σ) 0 M) : False := by
  have point (i : Four) : P i = L.o + L.t (P i) • L.v :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (h.1 i))
  have diff (i j : Four) : M.t (P i)-M.t (P j) = (L.t (P i)-L.t (P j))*⟪M.v,L.v⟫ := by
    rw [M.sub_t, show P i - P j = (L.t (P i)-L.t (P j)) • L.v by
      linear_combination (norm := module) point i - point j,real_inner_smul_right]
  obtain ⟨eq,i,j,ij,ji⟩ := d
  have z := k.2 (show (0:Four) < 1 by decide)
  simp only [Function.comp_apply,eq] at z
  have one : (0:Four) < σ 1 := by
    have ne := σ.injective.ne (show (0:Four) ≠ 1 by decide)
    rw [eq] at ne
    exact (Fin.zero_le _).lt_of_ne ne
  have pos := sub_pos.mpr z
  rw [diff] at pos
  have c := pos_of_mul_pos_right pos (sub_pos.mpr (h.2 one)).le
  have inv := sub_pos.mpr (k.2 ij)
  simp only [Function.comp_apply] at inv
  rw [diff] at inv
  exact inv.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.2 ji).le) c.le)

omit [InnerProductSpace ℝ E] in
theorem Family.perm (h : Family P r) (σ : Equiv.Perm Four) : Family (P ∘ σ) r :=
  ⟨h.1,fun _ _ ij => h.2 _ _ (σ.injective.ne ij)⟩

theorem persist {C : ℝ → Four → E} (hc : Continuous C) {u : ℝ}
    (op : InteriorLine (C u) (u*r)) :
    ∀ᶠ t in 𝓝 u, InteriorLine (C t) (t*r) := by
  obtain ⟨o,v,s,hs,h⟩ := op
  have ev : ∀ᶠ t in 𝓝 u, ∀ i, ‖C t i - (o+s i • v)‖ < t*r :=
    eventually_all.mpr fun i =>
      (show ContinuousAt (fun t => ‖C t i - (o+s i • v)‖) u by fun_prop).eventually_lt
        (show ContinuousAt (fun t => t*r) u by fun_prop) (h i)
  exact ev.mono fun _ ht => ⟨o,v,s,hs,ht⟩

theorem feasible_of_interior {R : ℝ} (h : Family P r) (hr : r ≤ R) (op : InteriorLine P r) :
    Feasible P r R := by
  obtain ⟨o,v,t,ht,e⟩ := op
  obtain ⟨_,hm⟩ := legal_of_points h o v t ht e
  exact feasible_of_legal hm hr

theorem min_both [FiniteDimensional ℝ E] {σ : Equiv.Perm Four} (d : Different σ)
    (C : ℝ → Four → E) (hc : Continuous C) (h1 : C 1 = P) (h : Family P r)
    {M : Axis E} (hL : Legal P r L) (hM : Legal (P ∘ σ) r M)
    (sep : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ i j, i ≠ j → 2*(t*r) < dist (C t i) (C t j)) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ Family (C u) (u*r) ∧
      (∃ K, Legal (C u) (u*r) K) ∧ (∃ N, Legal (C u ∘ σ) (u*r) N) ∧
      ∀ᶠ t in 𝓝[<] u, ¬(Feasible (C t) (t*r) r ∧ Feasible (C t ∘ σ) (t*r) r) := by
  have cs : Continuous (fun t => C t ∘ σ) := by unfold Function.comp; fun_prop
  let S := Set.Icc (0:ℝ) 1 ∩ ({t | Feasible (C t) (t*r) r} ∩ {t | Feasible (C t ∘ σ) (t*r) r})
  have compact : IsCompact S := isCompact_Icc.inter_right
    ((closed_feasible r C _ hc (by fun_prop)).inter (closed_feasible r _ _ cs (by fun_prop)))
  have mem : 1 ∈ S := by
    refine ⟨⟨zero_le_one,le_rfl⟩,?_⟩
    change Feasible (C 1) (1*r) r ∧ Feasible (C 1 ∘ σ) (1*r) r
    rw [h1,one_mul]
    exact ⟨feasible_of_legal hL le_rfl,feasible_of_legal hM le_rfl⟩
  obtain ⟨u,⟨⟨lo,hi⟩,hA,hB⟩,min⟩ := compact.exists_isMinOn ⟨1,mem⟩ continuousOn_id
  have ex : (∃ K, Legal (C u) (u*r) K) ∧ (∃ N, Legal (C u ∘ σ) (u*r) N) := by
    rcases hi.lt_or_eq with lt|eq
    · exact ⟨legal_of_feasible hA (sep u lo lt),legal_of_feasible hB
        (fun _ _ ij => sep u lo lt _ _ (σ.injective.ne ij))⟩
    · rw [eq,h1,one_mul]; exact ⟨⟨_,hL⟩,⟨_,hM⟩⟩
  have up := lo.lt_of_ne (by
    intro eq
    obtain ⟨⟨K,hK⟩,N,hN⟩ := ex
    rw [← eq,zero_mul] at hK hN
    exact incompatible_zero d hK hN)
  have fam : Family (C u) (u*r) := by
    rcases hi.lt_or_eq with lt|eq
    · exact ⟨mul_pos up h.1,fun i j ij => (sep u lo lt i j ij).le⟩
    · rwa [eq,h1,one_mul]
  refine ⟨u,up,hi,fam,ex.1,ex.2,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds up).filter_mono nhdsWithin_le_nhds] with t ht hp
  intro g
  exact (show t < u from ht).not_ge (min (show t ∈ S from ⟨⟨hp.le,le_trans (le_of_lt ht) hi⟩,g⟩))
end FourBalls

