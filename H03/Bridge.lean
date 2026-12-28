import HellyBalls
noncomputable section
open Finset Module
namespace Independent
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
def Separated (r : ℝ) (S : Finset (Space d)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*r < dist x y
def Hits (r : ℝ) (S : Finset (Space d)) :=
  ∃ a v : Space d, v ≠ 0 ∧ ∀ x ∈ S, ∃ t : ℝ, dist (a + t • v) x ≤ r
def InteriorHits (r : ℝ) (S : Finset (Space d)) :=
  ∃ a v : Space d, v ≠ 0 ∧ ∀ x ∈ S, ∃ t : ℝ, dist (a + t • v) x < r
def Test (d : ℕ) (r : ℝ) (k : ℕ) :=
  ∀ S : Finset (Space d), Separated r S →
    (∀ T ⊆ S, T.card ≤ k → Hits r T) → Hits r S

theorem upper (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) : Test d r (4*d-4) := by
  intro S sep hyp
  have dim : finrank ℝ (Space d) = d := by simp [Space]
  have h : HB.Apart id r S := by
    intro x hx y hy ne
    exact (disjoint_closedBall_closedBall_iff hr.le hr.le).mpr
      (by rw [← two_mul]; exact sep x hx y hy ne)
  exact HB.familyUpper d dim hd hr h hyp

theorem obstruction (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (Space d), S.card = 4*d-4 ∧ Separated r S ∧ ¬ Hits r S ∧
       ∀ T ⊆ S, T.card < S.card → InteriorHits r T := by
  classical
  have dim : finrank ℝ (Space d) = d-2+2 := by simp [Space]; omega
  obtain ⟨P,n,h,miss,del⟩ := HB.sharpFamily (m := d-2) dim (by omega) hr
  have sep := ((HB.apart_iff hr).mp h).2
  have inj : Function.Injective P := by
    intro x y eq
    by_contra ne
    have t := sep x (mem_univ _) y (mem_univ _) ne
    rw [eq,dist_self] at t
    linarith
  let S := univ.image P
  refine ⟨S,?_,?_,?_,?_⟩
  · unfold S
    rw [card_image_of_injective _ inj,n]
    omega
  · intro x hx y hy ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact sep i hi j hj (fun e => ne (congrArg P e))
  · rintro ⟨a,v,hv,g⟩
    exact miss ⟨a,v,hv,fun i hi => g (P i) (mem_image_of_mem P hi)⟩
  intro T sub lt
  obtain ⟨x,hx,absent⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨a,v,hv,g⟩ := del i
  refine ⟨a,v,hv,fun y hy => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (sub hy)
  exact g j (mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩)

theorem threshold (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Test d r k ↔ 4*d-4 ≤ k := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨S,n,sep,miss,proper⟩ := obstruction hd hr
    apply miss
    apply h S sep
    intro T sub size
    obtain ⟨a,v,hv,g⟩ := proper T sub (by omega)
    exact ⟨a,v,hv,fun x hx => (g x hx).imp fun _ e => e.le⟩
  · intro le S sep h
    exact upper hd hr S sep (fun T sub sz => h T sub (sz.trans le))

theorem uniform (hd : 3 ≤ d) (k : ℕ) :
    (∀ r : ℝ, 0 < r → Test d r k) ↔ 4*d-4 ≤ k :=
  ⟨fun h => (threshold hd zero_lt_one k).mp (h 1 zero_lt_one),
   fun le _ hr => (threshold hd hr k).mpr le⟩

theorem eight {r : ℝ} (hr : 0 < r) : Test 3 r 8 ∧ ¬ Test 3 r 7 := by
  rw [threshold (by decide) hr,threshold (by decide) hr]
  decide
#print Separated
#print Hits
#print InteriorHits
#print Test
#print axioms upper
#print axioms obstruction
#print axioms threshold
#print axioms uniform
#print axioms eight
#check @obstruction
#check @threshold
#check @uniform
#check @eight
end Independent
set_option pp.fullNames true in
#print HB.HellyAt
set_option pp.fullNames true in
#print HB.Apart
set_option pp.fullNames true in
#print HB.Transversal
set_option pp.fullNames true in
#print HB.StrictTransversal
set_option pp.fullNames true in
#print HB.Sep
set_option pp.fullNames true in
#print HB.Fits
set_option pp.fullNames true in
#print FourBalls.Axis.Hit
set_option pp.fullNames true in
#print HB.RowOK
set_option pp.fullNames true in
#check @HB.orderedHelly
set_option pp.fullNames true in
#check @HB.familyUpper
set_option pp.fullNames true in
#check @HB.sharpFamily
set_option pp.fullNames true in
#check @HB.sharpLower
set_option pp.fullNames true in
#check @HB.exactHelly
set_option pp.fullNames true in
#check @HB.helly_balls
