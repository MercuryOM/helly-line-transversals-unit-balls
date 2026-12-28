import Bridge
import Threshold

/- Local H03 interfaces. Both statements specialize OrderAudit.threshold,
   proved in Threshold.lean. Bridge concerns only the unordered test. -/
noncomputable section
namespace H03
open Module HB OrderAudit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {r : ℝ}

theorem preserveOrder (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r) (k : ℕ) :
    (∀ (ι : Type) (P : ι → E) (s : Finset ι) (R : ι → ι → Prop),
      Apart P r s → Total s R →
      (∀ t ⊆ s, t.card ≤ k → Reads P r t R) → Reads P r s R) ↔ 2*d-1 ≤ k :=
  OrderAudit.threshold d hd hd3 hr k true

theorem forgetOrder (d : ℕ) (hd : finrank ℝ E = d) (hd3 : 3 ≤ d) (hr : 0 < r) (k : ℕ) :
    (∀ (ι : Type) (P : ι → E) (s : Finset ι) (R : ι → ι → Prop),
      Apart P r s → Total s R →
      (∀ t ⊆ s, t.card ≤ k → Reads P r t R) → Transversal P r s) ↔ 2*d-1 ≤ k :=
  OrderAudit.threshold d hd hd3 hr k false

#check @preserveOrder
#check @forgetOrder
#print axioms preserveOrder
#print axioms forgetOrder
#print axioms HB.boundaryRows
end H03
