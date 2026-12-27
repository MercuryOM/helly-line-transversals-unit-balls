import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Module

noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Axis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  o : E
  v : E
  unit : ‖v‖ = 1

def Axis.atT (L : Axis E) (t : ℝ) := L.o + t • L.v
def Axis.t (L : Axis E) (p : E) := ⟪L.v, p - L.o⟫
def Axis.w (L : Axis E) (p : E) := p - L.atT (L.t p)
def Axis.Hit (L : Axis E) (r : ℝ) (p : E) := ‖L.w p‖ ≤ r
def Axis.Chord (L : Axis E) (r : ℝ) (p : E) := {t | dist (L.atT t) p ≤ r}
def Axis.Before (L : Axis E) (r : ℝ) (p q : E) :=
  (L.Chord r p).Nonempty ∧ (L.Chord r q).Nonempty ∧
  (∀ a ∈ L.Chord r p, ∀ b ∈ L.Chord r q, a ≤ b) ∧
  ∃ a ∈ L.Chord r p, ∃ b ∈ L.Chord r q, a < b

theorem Axis.perp (L : Axis E) (p : E) : ⟪L.v, L.w p⟫ = 0 := by
  unfold w atT t
  rw [← sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, L.unit]
  ring

theorem Axis.pyth (L : Axis E) (p : E) (a : ℝ) :
    dist (L.atT a) p ^ 2 = ‖L.w p‖ ^ 2 + (L.t p - a)^2 := by
  rw [dist_comm, dist_eq_norm, show p - L.atT a = L.w p + (L.t p - a) • L.v by unfold w atT; module,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm, L.perp, norm_smul, L.unit,
      Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem Axis.split (L : Axis E) (p q : E) :
    dist p q ^ 2 = ‖L.w p - L.w q‖ ^ 2 + (L.t p - L.t q)^2 := by
  rw [dist_eq_norm, show p - q = (L.w p - L.w q) + (L.t p - L.t q) • L.v by unfold w atT; module,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm, inner_sub_right, L.perp, L.perp,
      norm_smul, L.unit, Real.norm_eq_abs, mul_one, sq_abs]
  ring
theorem disjoint_iff {p q : E} {r : ℝ} (hr : 0 < r) :
    Disjoint (interior (Metric.closedBall p r)) (interior (Metric.closedBall q r)) ↔
    2*r ≤ dist p q := by
  rw [interior_closedBall _ hr.ne', interior_closedBall _ hr.ne', disjoint_ball_ball_iff hr hr, two_mul]

namespace Axis
variable {L : Axis E} {p q : E} {r a b : ℝ}

theorem foot (L : Axis E) (p : E) : dist (L.atT (L.t p)) p = ‖L.w p‖ := by
  rw [dist_comm, dist_eq_norm]; rfl

theorem Hit.mem (h : L.Hit r p) : L.t p ∈ L.Chord r p := by
  change dist _ _ ≤ _
  rwa [foot]

theorem hit_of_mem (h : a ∈ L.Chord r p) : L.Hit r p := by
  change dist _ _ ≤ _ at h
  exact le_trans ((sq_le_sq₀ (norm_nonneg _) (dist_nonneg (x := L.atT a) (y := p))).mp
    (by rw [pyth]; exact le_add_of_nonneg_right (sq_nonneg _))) h

theorem closer (h : a ∈ L.Chord r p) (h' : (L.t p - b)^2 < (L.t p - a)^2) :
    dist (L.atT b) p < r := by
  apply lt_of_lt_of_le _ (show dist (L.atT a) p ≤ r from h)
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, pyth, pyth]
  exact add_lt_add_right h' _

theorem apart (hs : 2*r ≤ dist p q) (h : b ∈ L.Chord r q) : r ≤ dist (L.atT b) p := by
  change dist _ _ ≤ _ at h
  linarith [dist_triangle_left p q (L.atT b)]

theorem ordered (hs : 2*r ≤ dist p q) (ht : L.t p < L.t q)
    (ha : a ∈ L.Chord r p) (hb : b ∈ L.Chord r q) : a ≤ b := by
  by_contra! bad
  have hq : a ≤ L.t q := by
    by_contra! h
    exact (apart hs (hit_of_mem hb).mem).not_gt
      (closer ha (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]))
  exact (apart (p := q) (q := p) (by rwa [dist_comm]) ha).not_gt
    (closer hb (by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr bad.le)]))

theorem coincident (hs : 2*r ≤ dist p q) (ht : L.t p = L.t q)
    (ha : a ∈ L.Chord r p) (hq : L.Hit r q) : a = L.t p := by
  by_contra h
  exact (apart hs hq.mem).not_gt (closer ha (by rw [← ht, sub_self, zero_pow (by decide)]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm h))))

theorem before_iff (hs : 2*r ≤ dist p q) :
    L.Before r p q ↔ L.Hit r p ∧ L.Hit r q ∧ L.t p < L.t q := by
  constructor
  · rintro ⟨_,_,h,a,ha,b,hb,hab⟩
    have hp := hit_of_mem ha
    have hq := hit_of_mem hb
    refine ⟨hp,hq,(h _ hp.mem _ hq.mem).lt_of_ne ?_⟩
    intro eq
    rw [coincident hs eq ha hq, coincident (by rwa [dist_comm]) eq.symm hb hp, eq] at hab
    exact lt_irrefl _ hab
  · rintro ⟨hp,hq,ht⟩
    exact ⟨⟨_,hp.mem⟩,⟨_,hq.mem⟩, fun _ ha _ hb => ordered hs ht ha hb,_,hp.mem,_,hq.mem,ht⟩

def rev (L : Axis E) : Axis E := ⟨L.o, -L.v, by rw [norm_neg, L.unit]⟩

@[simp] theorem rev_t (L : Axis E) (p : E) : L.rev.t p = -L.t p := inner_neg_left _ _
@[simp] theorem rev_w (L : Axis E) (p : E) : L.rev.w p = L.w p := by
  unfold w; rw [rev_t]; simp [atT, rev]
end Axis

variable {ι : Type*}
def Family (P : ι → E) (r : ℝ) :=
  0 < r ∧ ∀ i j, i ≠ j → 2*r ≤ dist (P i) (P j)
def Trans (P : ι → E) (r : ℝ) (L : Axis E) :=
  (∀ i, L.Hit r (P i)) ∧ Function.Injective (L.t ∘ P)
def Same (P : ι → E) (L M : Axis E) :=
  ∀ i j, L.t (P i) < L.t (P j) ↔ M.t (P i) < M.t (P j)
def Equivalent (P : ι → E) (L M : Axis E) := Same P L M ∨ Same P L M.rev
def AtMostTwo (P : ι → E) (r : ℝ) :=
  ∀ L M N, Trans P r L → Trans P r M → Trans P r N →
    Equivalent P L M ∨ Equivalent P L N ∨ Equivalent P M N

theorem trans_iff {P : ι → E} {r : ℝ} (h : Family P r) (L : Axis E) :
    Trans P r L ↔ (∀ i, (L.Chord r (P i)).Nonempty) ∧
    ∀ i j, i ≠ j → ¬ ∃ t, L.Chord r (P i) = {t} ∧ L.Chord r (P j) = {t} := by
  constructor
  · rintro ⟨hm,hi⟩
    refine ⟨fun i => ⟨_,(hm i).mem⟩, ?_⟩
    rintro i j ne ⟨a,ha,hb⟩
    have h₁ := (hm i).mem
    have h₂ := (hm j).mem
    rw [ha,Set.mem_singleton_iff] at h₁
    rw [hb,Set.mem_singleton_iff] at h₂
    exact ne (hi (h₁.trans h₂.symm))
  · rintro ⟨hm,hc⟩
    have hp := fun i => Axis.hit_of_mem (hm i).choose_spec
    refine ⟨hp, ?_⟩
    intro i j eq
    change L.t (P i) = L.t (P j) at eq
    by_contra ne
    refine hc i j ne ⟨L.t (P i),?_,?_⟩
    · exact Set.eq_singleton_iff_unique_mem.mpr ⟨(hp i).mem,fun _ ha =>
        Axis.coincident (h.2 i j ne) eq ha (hp j)⟩
    · rw [eq]
      exact Set.eq_singleton_iff_unique_mem.mpr ⟨(hp j).mem,fun _ ha =>
        Axis.coincident (h.2 j i (Ne.symm ne)) eq.symm ha (hp i)⟩
end FourBalls

