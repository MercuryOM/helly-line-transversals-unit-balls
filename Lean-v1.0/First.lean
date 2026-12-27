import Boxes
import TreeI
namespace FourBalls.Cert
noncomputable section
set_option maxHeartbeats 1600000

theorem first {s q v p x r y u a c Z H W : ℝ} (sq : UnitPair s q) (vp : UnitPair v p)
    (v1 : v < 1) (pp : 0 < p) (vs : v ≤ s) (xp : 0 < x) (x2 : x ≤ 2)
    (ry : UnitPair r y) (ua : UnitPair u a) (ux : u = x*r)
    (cu : c = q*a-s*u) (cp : 0 ≤ c) (Zp : 0 ≤ Z) (Zu : s*p-q*v ≤ Z)
    (hs : s ≤ H) (hq : q ≤ H) (hv : v+Z ≤ H) (ha : Z+a*p-v*u-x ≤ H)
    (wp : 0 ≤ W) (wz : Z ≤ W*x) (wg : 2*p ≤ W*2*p*(1+s)+x) :
    5/8*y+r*s*c < H+v*(1-q)*W := by
  refine coverage ?_ _ TI.tree (root sq.fst sq.le vp.fst v1.le xp.le x2 ry.fst ry.le) TI.accepted
  intro b i mem ok
  rcases mem with ⟨sl,st,vl,vt,xl,xt,rl,rt⟩
  have ul : val b.x*val b.r ≤ u := ux ▸ mul_le_mul xl rl (nn _) xp.le
  have ut : u ≤ val b.X*val b.R := ux ▸ mul_le_mul xt rt ry.fst (nn _)
  simp only [checkI,common,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  rify at ok
  simp only [castN,val_D] at ok
  rcases ok with (out|out)|⟨⟨⟨l,h⟩,hA⟩,ok⟩
  · linarith only [out,vs,st,vl]
  · linarith only [out,ul,ua.le]
  have ql : val i.q ≤ q := sq.lower st (l.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
  have qt : q ≤ val i.Q := sq.upper (nn _) sl (by linarith only [h])
  have at' : a ≤ val i.A := ua.upper (mul_nonneg (nn _) (nn _)) ul (by linarith only [hA])
  have qa := mul_le_mul qt at' ua.snd (nn _)
  have su := mul_le_mul sl ul (mul_nonneg (nn _) (nn _)) sq.fst
  rcases ok with out|⟨⟨⟨⟨⟨⟨⟨⟨pl,al⟩,hy⟩,hc⟩,hz⟩,hh⟩,hw⟩,hg⟩,last⟩
  · linarith only [out,qa,su,cu,cp]
  have ct : c ≤ val i.C := by linarith only [qa,su,cu,hc]
  have pl' : val i.p ≤ p := vp.lower vt (pl.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
  have al' : val i.a ≤ a := ua.lower ut (al.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
  have yt : y ≤ val i.Y := ry.upper (nn _) rl (by linarith only [hy])
  have zl : val i.Z ≤ Z := by
    rcases hz with h|h
    · linarith only [h,Zp]
    · linarith only [h,Zu,mul_le_mul sl pl' (nn _) sq.fst,mul_le_mul qt vt vp.fst (nn _)]
  have hl : val i.H ≤ H := by
    rcases hh with ((h|h)|h)|h
    · linarith only [h,hs,sl]
    · linarith only [h,hq,ql]
    · linarith only [h,hv,vl,zl]
    · linarith only [h,ha,zl,xt,mul_le_mul al' pl' (nn _) ua.snd,mul_le_mul vt ut ua.fst (nn _)]
  have wl : val i.W ≤ W := by
    rcases hw with (h|⟨_,h⟩)|⟨hp,h⟩
    · linarith only [h,wp]
    · apply le_of_mul_le_mul_right _ xp
      linarith only [mul_le_mul_of_nonneg_left xt (nn i.W),h,zl,wz]
    · have pos : 0 < val i.p := by linarith only [hp]
      have k : val i.W*2*val i.p*(1+s)+x ≤ 2*val i.p := by
        linarith only [h,xt,mul_le_mul_of_nonneg_left st
          (mul_nonneg (mul_nonneg (nn i.W) (by norm_num : (0:ℝ) ≤ 2)) pos.le)]
      have z : 0 ≤ 2-val i.W*2*(1+s) := by
        apply nonneg_of_mul_nonneg_left _ pos
        linarith only [k,xp]
      apply le_of_mul_le_mul_right _ (mul_pos (show 0 < 2*p by positivity)
        (show 0 < 1+s by linarith [sq.fst]))
      linarith only [k,wg,mul_le_mul_of_nonneg_left pl' z]
  have gl : val i.G ≤ 1-q := by rcases hg with h|h <;> linarith only [h,qt,sq.le']
  have gain := mul_le_mul (mul_le_mul vl gl (nn _) vp.fst) wl (nn _)
    (mul_nonneg vp.fst (sub_nonneg.mpr sq.le'))
  have rhs := mul_le_mul (mul_le_mul rt st sq.fst (nn _)) ct cp (mul_nonneg (nn _) (nn _))
  linarith only [last,gain,rhs,hl,yt]
#print axioms first
end
end FourBalls.Cert
