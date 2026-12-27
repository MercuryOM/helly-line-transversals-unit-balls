import Slide
import Mathlib.Analysis.Convex.Radon
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Submodule
namespace HB
variable {ι : Type} {s : Finset ι}
set_option maxHeartbeats 1000000
theorem joint {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (J : V →ₗ[ℝ] ℝ) (C : ι → Set V) (cv : ∀ i, Convex ℝ (C i))
    (cone : ∀ i x, x ∈ C i → ∀ a : ℝ, 0 < a → a • x ∈ C i)
    (h : ∀ t ⊆ s, t.card ≤ finrank ℝ V → ∃ x, 0 < J x ∧ ∀ i ∈ t, x ∈ C i) :
    ∃ x, 0 < J x ∧ ∀ i ∈ s, x ∈ C i := by
  obtain ⟨a,ha,_⟩ := h ∅ (empty_subset _) (by simp)
  have lt : finrank ℝ (LinearMap.ker J) < finrank ℝ V := Submodule.finrank_lt (by
    intro eq
    have m : a ∈ LinearMap.ker J := by rw [eq]; trivial
    exact ha.ne' m)
  let F := fun i => {v : LinearMap.ker J | v.val + a ∈ C i}
  have c (i : ι) (_ : i ∈ s) : Convex ℝ (F i) := by
    intro x hx y hy u v hu hv e
    change (u • x.val+v • y.val)+a ∈ C i
    rw [show u • x.val+v • y.val+a = u • (x.val+a)+v • (y.val+a) by
      linear_combination (norm := module) -congrArg (fun t : ℝ => t • a) e]
    exact cv i hx hy hu hv e
  obtain ⟨v,hv⟩ := Convex.helly_theorem' c (by
    intro t ht size
    obtain ⟨x,hx,hc⟩ := h t ht (by omega)
    have k : (J a / J x) • x - a ∈ LinearMap.ker J := by
      rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hx.ne',sub_self]
    refine ⟨⟨_,k⟩,Set.mem_iInter₂.mpr fun i hi => ?_⟩
    change (J a / J x) • x - a + a ∈ C i
    rw [sub_add_cancel]
    exact cone i x (hc i hi) _ (div_pos ha hx))
  exact ⟨v.val+a,by rw [map_add,show J v.val = 0 from v.property,zero_add]; exact ha,
    fun i hi => (Set.mem_iInter₂.mp hv i hi : v ∈ F i)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : ι → E} {r : ℝ} {L : Axis E}
def gain (L : Axis E) (u : E) := u - ⟪L.v,u⟫ • L.v
theorem gain_ort (L : Axis E) (u : E) : ⟪L.v,gain L u⟫ = 0 := by
  unfold gain
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,L.unit]; ring

theorem together [FiniteDimensional ℝ E] (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (u : E)
    (h : ∀ t ⊆ s, t.card ≤ 2*d-2 → ∃ p q, 0 < ⟪gain L u,q⟫ ∧ Push P r t L p q) :
    ∃ p q, 0 < ⟪gain L u,q⟫ ∧ Push P r s L p q := by
  let W := (ℝ ∙ L.v)ᗮ
  let : Fact (finrank ℝ E = d-1+1) := ⟨by omega⟩
  have size : finrank ℝ W = d-1 := finrank_orthogonal_span_singleton (by
    intro e; have := L.unit; simp [e] at this)
  let J : (W × W) →ₗ[ℝ] ℝ := ((innerₗ E (gain L u)).comp W.subtype).comp (LinearMap.snd ℝ W W)
  let C := fun i => {v : W × W | ‖L.w (P i)‖ = r →
    0 < ⟪L.w (P i),v.1.val+L.t (P i) • v.2.val⟫}
  have cv (i : ι) : Convex ℝ (C i) := by
    intro x hx y hy a b ha hb e hit
    specialize hx hit; specialize hy hit
    change 0 < ⟪L.w (P i), a • x.1.val + b • y.1.val + L.t (P i) • (a • x.2.val + b • y.2.val)⟫
    simp only [inner_add_right,real_inner_smul_right] at hx hy ⊢
    rcases ha.eq_or_lt with h|h
    · subst a; simp at e; subst b; simpa using hy
    linarith only [mul_pos h hx,mul_nonneg hb hy.le]
  have cone (i : ι) (x : W × W) (hx : x ∈ C i) (a : ℝ) (ha : 0 < a) : a • x ∈ C i := by
    intro hit
    specialize hx hit
    change 0 < ⟪L.w (P i), a • x.1.val + L.t (P i) • a • x.2.val⟫
    rw [smul_comm,← smul_add,real_inner_smul_right]
    exact mul_pos ha hx
  obtain ⟨v,hv,hc⟩ := joint (s := s) J C cv cone (by
    intro t ht sz
    rw [finrank_prod,size] at sz
    obtain ⟨p,q,hq,hp⟩ := h t ht (by omega)
    let w (a : E) : W := ⟨gain L a,mem_orthogonal_singleton_iff_inner_right.mpr (gain_ort L a)⟩
    refine ⟨(w p,w q),?_,?_⟩
    · change 0 < ⟪gain L u,gain L q⟫
      rw [show gain L q = q - ⟪L.v,q⟫ • L.v from rfl,inner_sub_right,real_inner_smul_right,real_inner_comm L.v,gain_ort]
      simpa using hq
    intro i hi hit
    specialize hp i hi hit
    change 0 < ⟪L.w (P i),gain L p+L.t (P i) • gain L q⟫
    simp only [gain,inner_add_right,real_inner_smul_right,inner_sub_right,real_inner_comm L.v,L.perp,mul_zero,sub_zero]
    simpa only [inner_add_right,real_inner_smul_right] using hp)
  exact ⟨v.1.val,v.2.val,hv,hc⟩
#print axioms together
