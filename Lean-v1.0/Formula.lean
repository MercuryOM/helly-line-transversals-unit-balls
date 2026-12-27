import First
import Second
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace FourBalls
open Cert
set_option maxHeartbeats 1200000

structure Frame (a b c d e f : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  A : ℝ
  v : ℝ
  p : ℝ
  Z : ℝ
  g : ℝ
  s : ℝ
  q : ℝ
  xp : 0 < x
  yp : 0 < y
  zp : 0 < z
  ua : UnitPair u A
  vp : UnitPair v p
  Zg : UnitPair Z g
  sq : UnitPair s q
  pp : 0 < p
  si : s = v*g+p*Z
  co : q = p*g-v*Z
  ct : 0 ≤ q*A-s*u
  ab : 0 ≤ A*p-u*v
  a12 : a = x^2-u^2
  b23 : b = y^2-v^2
  c34 : c = z^2-Z^2
  d13 : d = (x+y)^2-(A*p-u*v)^2
  e24 : e = (y+z)^2-q^2
  f14 : f = (x+y+z)^2-(u*q+A*s)^2
  an : 0 ≤ a
  bn : 0 ≤ b
  cn : 0 ≤ c
  dn : 0 ≤ d
  en : 0 ≤ e

private theorem square {u A s q : ℝ} (ua : UnitPair u A) (sq : UnitPair s q) :
    (u*q+A*s)^2 = u^2+s^2+2*u*s*(q*A-s*u) := by
  linear_combination s^2 * ua.eq + u^2 * sq.eq

theorem basic {v p Z g s q : ℝ}
    (vp : UnitPair v p) (Zg : UnitPair Z g) (sq : UnitPair s q)
    (si : s = v*g+p*Z) (co : q = p*g-v*Z) :
    v ≤ s ∧ s ≤ v+Z ∧ s*p-q*v = Z ∧ p ≤ q+s*Z ∧
    s^2 = v^2+Z^2+2*v*Z*q := by
  have eq : s^2 = v^2+Z^2+2*v*Z*q := by rw [si,co,mul_comm p g,mul_comm v Z]; exact square vp Zg
  have pos := mul_nonneg (mul_nonneg vp.fst Zg.fst) sq.snd
  refine ⟨?_,?_,?_,?_,eq⟩
  · nlinarith [sq.fst,sq_nonneg Z]
  · linarith [mul_le_mul_of_nonneg_left Zg.le' vp.fst,mul_le_mul_of_nonneg_right vp.le' Zg.fst]
  · rw [si,co]; linear_combination Z * vp.eq
  · have h : q*g+s*Z=p := by rw [si,co]; linear_combination p * Zg.eq
    linarith [mul_le_mul_of_nonneg_left Zg.le' sq.snd]

theorem lower {a b c d e f : ℝ} (F : Frame a b c d e f) (da : d ≤ a) (a1 : a < 1) :
    5/4 * Real.sqrt a < f-b-a := by
  rcases F with ⟨x,y,z,u,A,v,p,Z,g,s,q,xp,yp,zp,ua,vp,Zg,sq,pp,si,co,ct,ab,
    a12,b23,c34,d13,e24,f14,an,bn,cn,dn,en⟩
  obtain ⟨vs,sv,Zeq,peq,seq⟩ := basic vp Zg sq si co
  have ux : u ≤ x := by nlinarith only [xp,a12,an]
  have vy : v ≤ y := by nlinarith only [yp,b23,bn]
  have Zz : Z ≤ z := by nlinarith only [zp,c34,cn]
  have hq : q ≤ y+z := by nlinarith only [yp,zp,e24,en,add_pos yp zp]
  have dh : A*p-u*v ≤ x+y := by nlinarith only [d13,dn,add_pos xp yp]
  have x2 : x ≤ 2 := by nlinarith only [ua.le,ua.fst,a12,a1]
  have r0 := div_nonneg ua.fst xp.le
  have ry : UnitPair (u/x) (Real.sqrt a/x) := by
    refine ⟨r0,div_nonneg (Real.sqrt_nonneg _) xp.le,?_⟩
    rw [div_pow,div_pow,Real.sq_sqrt an]
    field_simp
    linarith
  have p2 : (A*p-u*v)^2 ≤ p^2 := by
    have h : A*p-u*v ≤ p := by
      linarith [mul_le_mul_of_nonneg_right ua.le' pp.le,mul_nonneg ua.fst vp.fst]
    nlinarith only [h,ab]
  have hxy : 2*p*(x+y) ≤ 2*p*p+x^2 := by
    linarith [sq_nonneg (x+y-p),sq_nonneg u]
  have wg : 2*p ≤ z/x*2*p*(1+s)+x := by
    field_simp
    have h₁ := mul_le_mul_of_nonneg_left peq pp.le
    have h₂ := mul_le_mul_of_nonneg_left hq pp.le
    have h₃ := mul_le_mul_of_nonneg_left Zz (mul_nonneg pp.le sq.fst)
    linarith
  have v1 : v < 1 := by nlinarith only [vp.eq,pp]
  have bound := first sq vp v1 pp vs xp x2 ry ua (by field_simp) rfl ct Zg.fst Zeq.le
    (show s ≤ y+z by linarith) hq (by linarith) (by linarith) (div_nonneg zp.le xp.le)
    (by rw [div_mul_cancel₀ _ xp.ne']; exact Zz) wg
  have bound' := mul_lt_mul_of_pos_right bound xp
  field_simp at bound'
  have yz := mul_le_mul_of_nonneg_right vy zp.le
  have cross := mul_le_mul_of_nonneg_left Zz (mul_nonneg vp.fst sq.snd)
  linarith only [square ua sq,a12,b23,c34,f14,cn,seq,bound',yz,cross]


private theorem trig {u A s q : ℝ} (ua : UnitPair u A) (sq : UnitPair s q) :
    (2*s*q*A+(1-2*s*s)*u)^2 + ((1-2*s*s)*A-2*s*q*u)^2 = 1 := by
  linear_combination ua.eq + 4*s^2*(A^2+u^2)*sq.eq

private theorem diff {u A v p s q Z : ℝ} (ua : UnitPair u A) (vp : UnitPair v p)
    (sq : UnitPair s q) (Zp : 0 ≤ Z) (Zeq : s*p-q*v = Z) :
    2*v*p*A+(1-2*v*v)*u ≤ 2*s*q*A+(1-2*s*s)*u + 2*Z := by
  let B := p*q-v*s
  let C := v*q+p*s
  have b : B^2+C^2=1 := by unfold B C; linear_combination (q^2+s^2)*vp.eq + sq.eq
  have k : C*u-B*A ≤ 1 := by linarith [sq_nonneg (C-u),sq_nonneg (B+A),ua.eq]
  have h : 2*v*p*A+(1-2*v*v)*u - (2*s*q*A+(1-2*s*s)*u) = 2*Z*(C*u-B*A) := by
    rw [← Zeq]; unfold B C
    linear_combination (2*s*q*A-2*s^2*u)*vp.eq + (2*v^2*u-2*v*p*A)*sq.eq
  linarith [mul_le_mul_of_nonneg_left k Zp]

theorem upper {a b c d e f : ℝ} (F : Frame a b c d e f) (fn : 0 ≤ f) :
    d-e-f ≤ 5/4 * Real.sqrt f := by
  rcases F with ⟨x,y,z,u,A,v,p,Z,g,s,q,xp,yp,zp,ua,vp,Zg,sq,pp,si,co,ct,ab,
    a12,b23,c34,d13,e24,f14,an,bn,cn,dn,en⟩
  obtain ⟨vs,sv,Zeq,peq,seq⟩ := basic vp Zg sq si co
  have ux : u ≤ x := by nlinarith only [xp,a12,an]
  have vy : v ≤ y := by nlinarith only [yp,b23,bn]
  have Zz : Z ≤ z := by nlinarith only [zp,c34,cn]
  have hq : q ≤ y+z := by nlinarith only [add_pos yp zp,e24,en]
  let j := 2*s*q*A+(1-2*s*s)*u
  have ju : j = 2*s*q*A+(1-2*s*s)*u := rfl
  have jp : 0 ≤ j := by linarith only [ju,ua.fst,mul_nonneg sq.fst ct]
  have j1 : j ≤ 1 := by
    nlinarith only [ju,trig ua sq,sq_nonneg ((1-2*s*s)*A-2*s*q*u)]
  have h : p^2-(A*p-u*v)^2 = u*(2*v*p*A+(1-2*v*v)*u) := by
    linear_combination -p^2*ua.eq + u^2*vp.eq
  have h' : (u*q+A*s)^2 = s^2+u*j := by
    unfold j; linear_combination square ua sq
  have ub : d-e-f ≤ 2*u*j := by
    have aux : 2*v*p*A+(1-2*v*v)*u ≤ j + 2*Z := diff ua vp sq Zg.fst Zeq
    linarith only [h,h',d13,e24,f14,vp.eq,sq.eq,b23,bn,mul_nonneg yp.le zp.le,
      sq_nonneg z,mul_le_mul ux Zz Zg.fst xp.le,mul_le_mul_of_nonneg_left aux ua.fst]
  rcases ua.fst.eq_or_lt with zero|up
  · rw [← zero] at ub; linarith only [ub,Real.sqrt_nonneg f]
  have ss : s ≤ y+z := by linarith only [sv,vy,Zz]
  have k := second sq ua rfl ct ju jp j1 ss hq up
  have lo : (u+(y+z))^2 ≤ (x+y+z)^2 := by
    rw [add_assoc x]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [ux]) 2
  have u2 : 64*(u*j)^2 ≤ 25*f := by
    linarith only [k,lo,f14,square ua sq]
  have hh : 2*u*j ≤ 5/4 * Real.sqrt f := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    linarith only [u2,Real.sq_sqrt fn]
  exact ub.trans hh

#print axioms lower
#print axioms upper
end FourBalls
