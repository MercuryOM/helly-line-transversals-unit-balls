import Geometry
noncomputable section
open scoped RealInnerProductSpace
open FourBalls Finset Module Filter Topology
namespace HB
set_option maxHeartbeats 1500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}

/-- A size test for every finite subfamily of a family of radius r. -/
def HellyAt (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) (k : ℕ) : Prop :=
  ∀ (ι : Type) (P : ι → E) (s : Finset ι), Apart P r s →
    (∀ t ⊆ s, t.card ≤ k → Transversal P r t) → Transversal P r s

variable [FiniteDimensional ℝ E] {r : ℝ}

theorem sharpFamily (hd : finrank ℝ E = m + 2) (hm : 1 ≤ m) (hr : 0 < r) :
    ∃ P : Label m → E, (univ : Finset (Label m)).card = 4*(m+2)-4 ∧
      Apart P r univ ∧ (¬ Transversal P r univ) ∧
      ∀ i, StrictTransversal P r (univ.erase i) := by
  let : NeZero m := ⟨by omega⟩
  let B : Axes m E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (by simp [Coord,hd]))
  obtain ⟨P,sep,miss,del⟩ := lower B
  refine ⟨fun i => r • P i,?_,(apart_iff hr).mpr ⟨hr,?_⟩,
    fun w => miss (line_iff.mp (pullBack (P := P) hr w)),fun i => pushForward (P := P) hr ?_⟩
  · simp [Label,RowId]; omega
  · intro i hi j hj ne
    rw [homDist hr,mul_comm (2:ℝ)]
    exact mul_lt_mul_of_pos_left (by simpa using sep.2 i hi j hj ne) hr
  obtain ⟨o,v,ne,h⟩ := del i
  exact ⟨o,v,ne,fun j hj => h j (mem_erase.mp hj).1⟩

theorem sharpLower (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r)
    (k : ℕ) (hk : HellyAt E r k) : 4*d-4 ≤ k := by
  by_contra! small
  obtain ⟨P,n,apart,miss,del⟩ :=
    sharpFamily (m := d-2) (show finrank ℝ E = d-2+2 by omega) (by omega) hr
  apply miss
  apply hk _ P univ apart
  intro t sub sz
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show t.card < (univ : Finset (Label (d-2))).card by omega)
  exact ((del i).sub (subset_erase.mpr ⟨sub,hi⟩)).weak

/-- Exact Helly number for unordered line transversals at every fixed positive radius. -/
theorem exactHelly (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r) :
    IsLeast {k : ℕ | HellyAt E r k} (4*d-4) :=
  ⟨fun _ _ _ h => familyUpper d hd hd3 hr h, fun k hk => sharpLower d hd hd3 hr k hk⟩

/-- Exact uniform test size when the common positive radius varies with the input. -/
theorem helly_balls (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) :
    IsLeast {k : ℕ | ∀ r : ℝ, 0 < r → HellyAt E r k} (4*d-4) :=
  ⟨fun _ hr => (exactHelly d hd hd3 hr).1,fun k hk => sharpLower d hd hd3 zero_lt_one k (hk 1 zero_lt_one)⟩

theorem three_dimensional (hd : finrank ℝ E = 3) (hr : 0 < r) :
    IsLeast {k : ℕ | HellyAt E r k} 8 := exactHelly 3 hd (by decide) hr
#print axioms sharpFamily
#print axioms sharpLower
#print axioms exactHelly
#print axioms helly_balls
#print axioms three_dimensional
#check @helly_balls
#check @exactHelly
#check @sharpFamily
#check @familyUpper
