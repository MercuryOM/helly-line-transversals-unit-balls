import Strict
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

variable (B : Axes m E) {δ ε : ℝ}
theorem hitLevel {p : E} {L : Axis E} {t : ℝ} (h : dist (L.atT t) p ≤ 1) (s : Bool) :
    |sign s*⟪Z B,L.atT t⟫-sign s*⟪Z B,p⟫| ≤ 1 := by
  rw [← mul_sub,abs_mul,sign_abs,one_mul]
  exact (zdist B _ _).trans h

theorem bracket (j : Fin m) :
    ht (some (j,false))+2 < mid m ∧ mid m+2 < ht (some (j,true)) := by
  unfold mid ht
  simp [layer]
  have k : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
  constructor <;> linarith [show (0:ℝ) ≤ j.val by positivity]

theorem along (L : Axis E) (v : E) (t : ℝ) :
    ⟪v,L.atT t⟫ = ⟪v,L.o⟫ + t*⟪v,L.v⟫ := by
  rw [Axis.atT,inner_add_right,real_inner_smul_right]

theorem ruledOut [NeZero m] (he : 0 < ε) (ed : ε < δ) (L : Axis E)
    (fit : Fits (centers B δ ε) 1 univ L)
    (ord : L.t (core B ε false) < L.t (core B ε true)) : False := by
  let a := L.t (core B ε false)
  let b := L.t (core B ε true)
  have ha : dist (L.atT a) (core B ε false) ≤ 1 :=
    (fit (.inl false) (mem_univ _)).mem
  have hb : dist (L.atT b) (core B ε true) ≤ 1 :=
    (fit (.inl true) (mem_univ _)).mem
  obtain ⟨s,hs⟩ : ∃ s, 0 ≤ sign s * ⟪Z B,L.v⟫ := by
    rcases le_total 0 ⟪Z B,L.v⟫ with p|p
    · exact ⟨true,by simpa [sign]⟩
    exact ⟨false,by simpa [sign]⟩
  let f := X B - (ε*sign s) • Z B
  have u : ⟪f,L.o⟫+a*⟪f,L.v⟫ < 0 := by
    rw [← along]
    simpa [sign,f] using centerForce B he false s ha
  have v : 0 < ⟪f,L.o⟫+b*⟪f,L.v⟫ := by
    rw [← along]
    simpa [sign,f] using centerForce B he true s hb
  let t := fun i => L.t (outer B δ ε s i)
  have hit (i : RowId m) : dist (L.atT (t i)) (outer B δ ε s i) ≤ 1 :=
    (fit (.inr (s,i)) (mem_univ _)).mem
  let height := fun z : ℝ => sign s*⟪Z B,L.atT z⟫
  have mono : Monotone height := by
    intro x y h
    unfold height
    rw [along,along]
    linarith [mul_le_mul_of_nonneg_right h hs]
  have bound (i : RowId m) : |height (t i)-ht i| ≤ 1 := by
    have l := hitLevel B (hit i) s
    rw [outer_z,level,← mul_assoc,sign_mul,one_mul] at l
    exact l
  have high (i : RowId m) : b < t i := by
    apply lt_of_not_ge
    intro g
    have h := hitLevel B hb s
    rw [core_z,mul_zero,sub_zero] at h
    have k : height b ≤ 1 := (le_abs_self _).trans h
    linarith [mono g,(abs_le.mp (bound i)).1,ht_low i]
  have positive (i : RowId m) : 0 < ⟪Q B i,L.atT (t i)⟫ := by
    have e : 0 < ⟪f,L.atT (t i)⟫ := by rw [along]; exact linExt _ _ _ _ _ ord (high i) u v
    exact e.trans (farForce B he ed s i (hit i))
  have coord (j : Fin m) : 0 < ⟪Y B j,L.atT (t none)⟫ := by
    have ba := bracket j
    change ht (some (j,false))+2 < ht none ∧ ht none+2 < ht (some (j,true)) at ba
    have below : t (some (j,false)) < t none := by
      apply lt_of_not_ge
      intro k
      linarith [mono k,(abs_le.mp (bound none)).1,(abs_le.mp (bound (some (j,false)))).2]
    have above : t none < t (some (j,true)) := by
      apply lt_of_not_ge
      intro k
      linarith [mono k,(abs_le.mp (bound none)).2,(abs_le.mp (bound (some (j,true)))).1]
    rw [along]
    apply linMid _ _ _ _ _ below above <;> rw [← along]
    · exact positive (some (j,false))
    exact positive (some (j,true))
  have k := positive none
  rw [Q,inner_neg_left,sum_inner] at k
  linarith [sum_pos (s := univ) (fun j _ => coord j) univ_nonempty]

theorem excluded [NeZero m] (he : 0 < ε) (ed : ε < δ) :
    ¬ ∃ L, Fits (centers B δ ε) 1 univ L := by
  rintro ⟨L,fit⟩
  have ne := fit.ne (separated B δ he) (mem_univ (.inl false)) (mem_univ (.inl true)) (by simp)
  simp only [centers] at ne
  rcases ne.lt_or_gt with lt|lt
  · exact ruledOut B he ed L fit lt
  exact ruledOut B he ed L.rev (fun i hi => by unfold Axis.Hit; rw [Axis.rev_w]; exact fit i hi) (by simpa)
#print axioms excluded
