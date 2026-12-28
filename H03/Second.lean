import Boxes
import TreeII
namespace FourBalls.Cert
noncomputable section
set_option maxHeartbeats 1600000

theorem second {s q u a c j m : ℝ} (sq : UnitPair s q) (ua : UnitPair u a)
    (cu : c = q*a-s*u) (cp : 0 ≤ c) (ju : j = 2*s*q*a+(1-2*s*s)*u)
    (jp : 0 ≤ j) (j1 : j ≤ 1) (ms : s ≤ m) (mq : q ≤ m) (up : 0 < u) :
    64*(u*j)^2 < 25*(m^2-s^2 + 2*u*(m-s*c)) := by
  refine coverage ?_ _ TII.tree (root sq.fst sq.le ua.fst ua.le (x := 0) (by norm_num)
    (by norm_num) (r := 0) (by norm_num) (by norm_num)) TII.accepted
  intro b i mem ok
  rcases mem with ⟨sl,st,vl,vt,_⟩
  simp only [checkII,common,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rify at ok
  simp only [castN,val_D] at ok
  obtain ⟨⟨⟨l,h⟩,ha⟩,ok⟩ := ok
  have ql : val i.q ≤ q := sq.lower st (l.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
  have qt : q ≤ val i.Q := sq.upper (nn _) sl (by linarith only [h])
  have at' : a ≤ val i.A := ua.upper (nn _) vl (by linarith only [ha])
  have qa := mul_le_mul qt at' ua.snd (nn _)
  have su := mul_le_mul sl vl (nn _) sq.fst
  rcases ok with out|⟨⟨⟨⟨hc,hm⟩,hb⟩,hj⟩,last⟩
  · linarith only [out,qa,su,cu,cp]
  have ct : c ≤ val i.C := by linarith only [qa,su,cu,hc]
  have ml : val i.M ≤ m := by rcases hm with h|h <;> linarith only [h,ql,sl,ms,mq]
  have bl : val i.B * u ≤ m^2-s^2 := by
    rcases hb with h|h
    · rw [show val i.B = 0 by linarith only [h],zero_mul]
      nlinarith only [mul_self_le_mul_self sq.fst ms]
    · linarith only [h,mul_le_mul_of_nonneg_left vt (nn i.B),
        mul_self_le_mul_self (nn i.q) (ql.trans mq),mul_self_le_mul_self sq.fst st]
  have jt : j ≤ val i.J := by
    rcases hj with h|⟨l,r⟩
    · linarith only [h,j1]
    have h₁ := mul_le_mul st qa (mul_nonneg sq.snd ua.snd) (nn _)
    have h₂ := mul_le_mul_of_nonneg_right (mul_self_le_mul_self (nn _) sl) ua.fst
    rcases le_total 0 (1-2*val b.s*val b.s) with p|p
    · linarith only [ju,r,h₁,h₂,mul_le_mul_of_nonneg_left vt p]
    · linarith only [ju,l,h₁,h₂,mul_le_mul_of_nonpos_left vl p]
  have bound : 64*u*j*j + 50*s*c < 25*val i.B+50*m := by
    have h₁ := mul_le_mul vt (mul_self_le_mul_self jp jt) (mul_nonneg jp jp) (nn _)
    have h₂ := mul_le_mul st ct cp (nn _)
    linarith only [h₁,h₂,ml,last]
  linarith only [mul_lt_mul_of_pos_right bound up,bl]
#print axioms second
end
end FourBalls.Cert
