import Vote
import Lower
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

variable {ι : Type*} {P : ι → E} {r : ℝ} {s : Finset ι}

/-- Pairwise disjoint closed balls, including their boundaries. -/
def Apart (P : ι → E) (r : ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    Disjoint (Metric.closedBall (P i) r) (Metric.closedBall (P j) r)

/-- One affine line, independent hit parameters, tangency allowed. -/
def Transversal (P : ι → E) (r : ℝ) (s : Finset ι) : Prop :=
  ∃ o v : E, v ≠ 0 ∧ ∀ i ∈ s, ∃ t : ℝ, o + t • v ∈ Metric.closedBall (P i) r

def StrictTransversal (P : ι → E) (r : ℝ) (s : Finset ι) : Prop :=
  ∃ o v : E, v ≠ 0 ∧ ∀ i ∈ s, ∃ t : ℝ, o + t • v ∈ Metric.ball (P i) r

theorem StrictTransversal.weak (h : StrictTransversal P r s) : Transversal P r s := by
  obtain ⟨o,v,ne,g⟩ := h
  exact ⟨o,v,ne,fun i hi => (g i hi).imp fun _ a => Metric.ball_subset_closedBall a⟩

theorem StrictTransversal.sub {t : Finset ι} (h : StrictTransversal P r s) (k : t ⊆ s) :
    StrictTransversal P r t := by
  obtain ⟨o,v,ne,g⟩ := h
  exact ⟨o,v,ne,fun i hi => g i (k hi)⟩

theorem homDist (hr : 0 < r) (p q : E) : dist (r • p) (r • q) = r*dist p q := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr,dist_eq_norm]

theorem pullBack (hr : 0 < r) (h : Transversal (fun i => r • P i) r s) :
    Transversal P 1 s := by
  obtain ⟨o,v,ne,g⟩ := h
  refine ⟨r⁻¹ • o,r⁻¹ • v,smul_ne_zero (inv_ne_zero hr.ne') ne,fun i hi => ?_⟩
  obtain ⟨t,ht⟩ := g i hi
  refine ⟨t,Metric.mem_closedBall.mpr ?_⟩
  apply le_of_mul_le_mul_left _ hr
  rw [← homDist hr,smul_comm t r⁻¹,← smul_add,smul_inv_smul₀ hr.ne',mul_one]
  exact ht

theorem pushForward (hr : 0 < r) (h : StrictTransversal P 1 s) :
    StrictTransversal (fun i => r • P i) r s := by
  obtain ⟨o,v,ne,g⟩ := h
  refine ⟨r • o,r • v,smul_ne_zero hr.ne' ne,fun i hi => ?_⟩
  obtain ⟨t,ht⟩ := g i hi
  refine ⟨t,Metric.mem_ball.mpr ?_⟩
  rw [smul_comm t r,← smul_add,homDist hr]
  exact mul_lt_of_lt_one_right hr (Metric.mem_ball.mp ht)

section
variable {α : Type} {C : α → E} {S : Finset α}

theorem apart_iff (hr : 0 < r) : Apart C r S ↔ Sep C r S := by
  simp only [Apart,disjoint_closedBall_closedBall_iff hr.le hr.le,Sep,hr,true_and,two_mul]

theorem line_iff : Transversal C r S ↔ ∃ L, Fits C r S L := by
  constructor
  · rintro ⟨o,v,ne,h⟩
    have pos := norm_pos_iff.mpr ne
    let L : Axis E := ⟨o,‖v‖⁻¹ • v,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
      inv_mul_cancel₀ pos.ne']⟩
    refine ⟨L,fun i hi => ?_⟩
    obtain ⟨t,ht⟩ := h i hi
    apply Axis.hit_of_mem (a := t*‖v‖)
    change dist (o+(t*‖v‖) • ‖v‖⁻¹ • v) (C i) ≤ r
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ pos.ne',mul_one]
    exact ht
  rintro ⟨L,h⟩
  exact ⟨L.o,L.v,norm_ne_zero_iff.mp (by simp [L.unit]),fun i hi => ⟨_,(h i hi).mem⟩⟩

variable [FiniteDimensional ℝ E]
theorem standardUpper (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (hr : 0 < r) (h : Apart C r S)
    (hyp : ∀ t ⊆ S, t.card ≤ 4*d-4 → Transversal C r t) : Transversal C r S :=
  line_iff.mpr (upper d hd hd3 ((apart_iff hr).mp h) (fun t sub sz => line_iff.mp (hyp t sub sz)))
end

variable [FiniteDimensional ℝ E]
theorem familyUpper (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d)
    (hr : 0 < r) (h : Apart P r s)
    (hyp : ∀ t ⊆ s, t.card ≤ 4*d-4 → Transversal P r t) : Transversal P r s := by
  classical
  let f : Fin s.card ≃ s := Fintype.equivOfCardEq (by simp)
  let g := fun i => (f i).val
  let C := fun i => P (g i)
  have G : Apart C r univ := fun i _ j _ ne => h _ (f i).property _ (f j).property
    (fun e => ne (f.injective (Subtype.ext e)))
  obtain ⟨o,v,ne,k⟩ := standardUpper d hd hd3 hr G (by
    intro t _ size
    have b : t.image g ⊆ s := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (f i).property
    obtain ⟨o,v,ne,l⟩ := hyp _ b (card_image_le.trans size)
    exact ⟨o,v,ne,fun i hi => l (g i) (mem_image_of_mem _ hi)⟩)
  refine ⟨o,v,ne,fun i hi => ?_⟩
  obtain ⟨j,e⟩ := f.surjective ⟨i,hi⟩
  simpa [C,g,e] using k j (mem_univ j)
#print axioms familyUpper
#print axioms line_iff
#print axioms apart_iff
