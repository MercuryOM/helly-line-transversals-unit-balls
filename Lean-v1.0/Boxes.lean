import Mathlib.Tactic.Ring
import Check
namespace FourBalls.Cert
noncomputable section
def val (n : ℕ) : ℝ := n / 4294967296
@[simp] theorem val_zero : val 0 = 0 := by norm_num [val]
@[simp] theorem val_D : val D = 1 := by norm_num [val,D]
theorem castN (n : ℕ) : (n : ℝ) = 4294967296 * val n := by unfold val; ring
theorem nn (n : ℕ) : 0 ≤ val n := by unfold val; positivity

def InBox (b : Box) (s v x r : ℝ) :=
  val b.s ≤ s ∧ s ≤ val b.t ∧ val b.v ≤ v ∧ v ≤ val b.b ∧ val b.x ≤ x ∧
    x ≤ val b.X ∧ val b.r ≤ r ∧ r ≤ val b.R

theorem coverage {α : Type} {f : Box → α → Bool} {s v x r : ℝ} {P : Prop}
    (leaf : ∀ b i, InBox b s v x r → f b i = true → P)
    (b : Box) (t : Tree α) (mem : InBox b s v x r) (ok : test f b t = true) : P := by
  induction t generalizing b with
  | leaf i => exact leaf b i mem ok
  | fork j m l r' il ir =>
    rw [test,Bool.and_eq_true] at ok
    suffices InBox (b.cut j m true) s v x r ∨ InBox (b.cut j m false) s v x r by
      exact this.elim (fun h => il _ h ok.1) (fun h => ir _ h ok.2)
    rcases mem with ⟨a,c,d,e,g,h,i,k⟩
    match j with
    | 0 => exact (le_total s (val m)).imp (fun u => ⟨a,u,d,e,g,h,i,k⟩) (fun u => ⟨u,c,d,e,g,h,i,k⟩)
    | 1 => exact (le_total v (val m)).imp (fun u => ⟨a,c,d,u,g,h,i,k⟩) (fun u => ⟨a,c,u,e,g,h,i,k⟩)
    | 2 => exact (le_total x (val m)).imp (fun u => ⟨a,c,d,e,g,u,i,k⟩) (fun u => ⟨a,c,d,e,u,h,i,k⟩)
    | _+3 => exact (le_total r (val m)).imp (fun u => ⟨a,c,d,e,g,h,i,u⟩) (fun u => ⟨a,c,d,e,g,h,u,k⟩)

theorem root {s v x r : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (x0 : 0 ≤ x) (x2 : x ≤ 2) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    InBox ⟨0,D,0,D,0,8589934592,0,D⟩ s v x r := by
  simp only [InBox,val_zero,val_D, show val 8589934592 = 2 by norm_num [val]]
  exact ⟨s0,s1,v0,v1,x0,x2,r0,r1⟩

structure UnitPair (s q : ℝ) : Prop where
  fst : 0 ≤ s
  snd : 0 ≤ q
  eq : s^2 + q^2 = 1

variable {s q : ℝ}
theorem UnitPair.le (h : UnitPair s q) : s ≤ 1 := by nlinarith [h.eq, sq_nonneg q]
theorem UnitPair.le' (h : UnitPair s q) : q ≤ 1 := by nlinarith [h.eq, sq_nonneg s]

theorem UnitPair.lower (h : UnitPair s q) {t : ℝ} {n : ℕ}
    (st : s ≤ t) (e : val n = 0 ∨ val n*val n + t*t ≤ 1) : val n ≤ q := by
  rcases e with e|e
  · exact e.le.trans h.snd
  · nlinarith [h.eq,h.snd,mul_self_le_mul_self h.fst st]

theorem UnitPair.upper (h : UnitPair s q) {t : ℝ} {n : ℕ}
    (ht : 0 ≤ t) (ts : t ≤ s) (e : 1 ≤ val n*val n + t*t) : q ≤ val n := by
  nlinarith [h.eq,nn n,mul_self_le_mul_self ht ts]

end
end FourBalls.Cert
