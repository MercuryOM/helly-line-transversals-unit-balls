import Motion
noncomputable section
open scoped RealInnerProductSpace
namespace FourBalls
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000
variable {a b c d : E} {L M : Axis E}

abbrev Pair (L : Axis E) := L.Pair (1/2)

theorem between (ab : Pair L a b) (bc : Pair L b c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖(b-a)-t • (c-a)‖ ≤ 1 := by
  have x := ab.2.2.2
  have y := bc.2.2.2
  let t := (L.t b-L.t a)/(L.t c-L.t a)
  have den := sub_pos.mpr (x.trans y)
  have tp : 0 < t := div_pos (sub_pos.mpr x) den
  have lt : t < 1 := (div_lt_one den).mpr (by linarith)
  have e : (b-a)-t • (c-a) = (1-t) • (L.w b-L.w a)+t • (L.w b-L.w c) := by
    have eq : t*(L.t c-L.t a) = L.t b-L.t a := div_mul_cancel₀ _ den.ne'
    have k := congrArg (fun z : ℝ => z • L.v) eq
    unfold Axis.w Axis.atT
    linear_combination (norm := module) - k
  refine ⟨t,tp,lt,?_⟩
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos tp,abs_of_pos (sub_pos.mpr lt)]
  linarith [mul_le_mul_of_nonneg_left (Axis.transverse ab.2.1 ab.1) (sub_nonneg.mpr lt.le),
    mul_le_mul_of_nonneg_left (Axis.transverse bc.1 bc.2.1) tp.le]

theorem Pair.rev (h : Pair L a b) : Pair L.rev b a := by
  unfold Pair Axis.Pair Axis.Hit
  simp only [Axis.rev_w,Axis.rev_t,neg_lt_neg_iff,dist_comm b a]
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem endpoint (ab : Pair L a b) (bc : Pair L b c) :
    0 < ⟪b-a,c-a⟫ := by
  obtain ⟨t,tp,_,h⟩ := between ab bc
  have h₁ := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at h₁
  have h₂ := nonnegG ab
  unfold G gap at h₂; rw [dist_comm,dist_eq_norm] at h₂
  have ne : c-a ≠ 0 := sub_ne_zero.mpr (fun eq => (ab.2.2.2.trans bc.2.2.2).ne' (congrArg L.t eq))
  apply pos_of_mul_pos_right _ tp.le
  linarith [mul_pos (sq_pos_of_pos tp) (sq_pos_of_pos (norm_pos_iff.mpr ne))]

theorem exchanged (ab : Pair L a b) (_bc : Pair L b c) (ac : Pair M a c) (cb : Pair M c b) :
    L.t c-L.t b < 1 := by
  obtain ⟨t,tp,lt,h⟩ := between ac cb
  have k := (real_inner_le_norm L.v _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [L.unit,inner_sub_right,real_inner_smul_right,← L.sub_t,← L.sub_t] at k
  linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr ab.2.2.2)]

theorem absmall (l : Row L a b c d) (m : Row M a c d b) : G a b < 1 := by
  have dot := endpoint (Pair.rev m.cd) (Pair.rev m.ac)
  rw [L.split_inner] at dot
  have t := Axis.acute l.bc l.cd
  have v := Axis.transverse l.ab.1 l.ab.2.1
  have cmp : L.t b-L.t a < 1 := by
    by_contra! ge
    have k := real_inner_le_norm (L.w d-L.w b) (L.w a-L.w b)
    rw [norm_sub_rev (L.w d)] at k
    linarith [mul_lt_mul_of_pos_left t (sub_pos.mpr l.ab.2.2.2),
      mul_le_mul_of_nonneg_left (show ‖L.w a-L.w b‖ ≤ L.t b-L.t a by linarith) (norm_nonneg (L.w b-L.w d))]
  unfold G gap; rw [L.split]
  nlinarith [norm_nonneg (L.w a-L.w b),l.ab.2.2.2]

theorem pin_last (ab : Pair L a b) (p : Pin (L.w b) (L.w c) (L.w d))
    (bd : Pair L b d) (dot : 0 < ⟪d-b,a-b⟫) : False := by
  rw [L.split_inner,p.2.2,sub_self,inner_zero_left,add_zero] at dot
  exact dot.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bd.2.2.2.le) (sub_nonpos.mpr ab.2.2.2.le))

theorem pin_skip (l : Row L a b c d) (ad : Pair M a d) (db : Pair M d b)
    (p : Pin (L.w a) (L.w b) (L.w d)) : False := by
  have k := Axis.acute l.bc l.cd
  rw [p.2.1,p.2.2,show -L.w a-L.w a = -((2:ℝ) • L.w a) by module,
    norm_neg,norm_smul,p.1,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at k
  linarith [exchanged l.ab l.bd ad db]


private theorem scalar_tri {x y h t : ℝ} (xp : 0 < x) (hp : 0 ≤ h)
    (gt : h < y) (sm : (x+y)^2 < 2) (ac : 1 ≤ x^2+h^2) (cb : 1 ≤ y^2+h^2)
    (_tp : 0 < t) (lt : t < 1) (bad : (x+y-t*x)^2+t^2*h^2 ≤ 1) : False := by
  have xy : x < y := by
    by_contra! g
    nlinarith [mul_self_lt_mul_self hp gt,mul_self_le_mul_self (hp.trans gt.le) g]
  have hx : x ≤ h := by
    by_contra! g
    nlinarith [mul_self_lt_mul_self hp g,mul_self_lt_mul_self xp.le xy]
  have p : 0 < h+(1-t)*x := by have := sub_pos.mpr lt; positivity
  have k := mul_self_lt_mul_self p.le (show h+(1-t)*x < x+y-t*x by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ (1-t)*x from mul_nonneg (by linarith) xp.le)
  have h₂ := mul_le_mul_of_nonneg_left (mul_self_le_mul_self xp.le hx) (sq_nonneg t)
  linarith [mul_nonneg (sq_nonneg (1-t)) (sq_nonneg x)]

theorem pin_adb (l : Row L a b c d) (m : Row M a c d b)
    (pin : Pin (M.w a) (M.w d) (M.w b)) : False := by
  have small := absmall l m
  have ac := nonnegG m.ab
  have cb := nonnegG m.bd
  have acut := Axis.acute m.bc m.cd
  unfold G gap at small ac cb
  rw [M.split,pin.2.2,sub_self,norm_zero] at small
  rw [M.split,norm_sub_rev] at ac
  rw [M.split,pin.2.2] at cb
  rw [pin.2.2] at acut
  obtain ⟨t,tp,lt,h⟩ := between l.ab l.bc
  apply scalar_tri (sub_pos.mpr m.ab.2.2.2) (norm_nonneg _) acut (by linarith) (by linarith)
    (by linarith) tp lt
  have e (x : E) : x-a = (M.t x-M.t a) • M.v+(M.w x-M.w a) := by
    unfold Axis.w Axis.atT; module
  have k := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h
  rw [e b,e c,pin.2.2,sub_self,add_zero,
    show (M.t b-M.t a) • M.v - t • ((M.t c-M.t a) • M.v+(M.w c-M.w a)) =
      ((M.t b-M.t a)-t*(M.t c-M.t a)) • M.v - t • (M.w c-M.w a) by module,
    norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,inner_sub_right,M.perp,M.perp,
    norm_smul,norm_smul,M.unit,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,mul_pow,sq_abs] at k
  linarith

theorem pin_abc (l : Row L a b c d) (p : Pin (L.w a) (L.w b) (L.w c)) :
    5/4*Real.sqrt (G a b) < G a d-G b c-G a b := by
  have hb := nonnegG l.bd
  have hc := nonnegG l.cd
  have hd := l.cd.2.1.sq
  have xa : G a b = (L.t b-L.t a)^2 := by
    unfold G; rw [Axis.gap_eq L,p.2.1,add_neg_cancel,norm_zero,norm_neg,p.1]; ring
  have xb : G b c = (L.t c-L.t b)^2 := by
    unfold G; rw [Axis.gap_eq L,p.2.1,p.2.2,neg_add_cancel,norm_zero,norm_neg,p.1]; ring
  unfold G gap at hb hc
  rw [L.split,p.2.1,norm_sub_sq_real,norm_neg,inner_neg_left,p.1] at hb
  rw [L.split,p.2.2] at hc
  have t : 5/8 < L.t d-L.t b := by
    have s := hc
    rw [norm_sub_sq_real,p.1] at s
    nlinarith only [s,hb,hd,l.bd.2.2.2,
      mul_self_le_mul_self (sub_pos.mpr l.cd.2.2.2).le
        (show L.t d-L.t c ≤ L.t d-L.t b by linarith [l.bc.2.2.2])]
  rw [xa,xb,Real.sqrt_sq (sub_pos.mpr l.ab.2.2.2).le]
  unfold G gap
  rw [L.split]
  linarith only [hc,mul_lt_mul_of_pos_left t (sub_pos.mpr l.ab.2.2.2),
    mul_pos (sub_pos.mpr l.bc.2.2.2) (sub_pos.mpr l.cd.2.2.2)]

private theorem sign (h : M.Hit (1/2) a) (eq : ‖L.w a‖ = 1/2) :
    ‖M.atT (M.t a)-L.atT (L.t a)‖^2 ≤ 2*⟪L.w a,M.atT (M.t a)-L.o⟫ := by
  have k := h.sq
  rw [show M.w a = L.w a-(M.atT (M.t a)-L.atT (L.t a)) by unfold Axis.w; abel,
    norm_sub_sq_real,eq,show M.atT (M.t a)-L.atT (L.t a) =
      M.atT (M.t a)-L.o-L.t a • L.v by unfold Axis.atT; abel] at k
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm L.v,L.perp] at k
  rw [show M.atT (M.t a)-L.atT (L.t a) = M.atT (M.t a)-L.o-L.t a • L.v by unfold Axis.atT; abel]
  linarith

theorem unique (lac : Pair L a c) (mac : Pair M a c) (mcd : Pair M c d)
    (p : Pin (L.w a) (L.w c) (L.w d)) (lb : L.t b < L.t c) (mb : M.t c < M.t b) : False := by
  have ka := sign (L := L) mac.1 p.1
  have kc := sign (L := L) mac.2.1 (by rw [p.2.1,norm_neg,p.1])
  have kd := sign (L := L) mcd.2.1 (by rw [p.2.2,p.1])
  let u := L.w a
  let f := fun x => ⟪u,M.atT (M.t x)-L.o⟫
  rw [p.2.1,inner_neg_left] at kc
  rw [p.2.2] at kd
  have fa : 0 ≤ f a := by unfold f u; linarith [sq_nonneg (M.atT (M.t a)-L.atT (L.t a) |> norm)]
  have fc : f c ≤ 0 := by unfold f u; linarith [sq_nonneg ‖M.atT (M.t c)-L.atT (L.t c)‖]
  have fd : 0 ≤ f d := by unfold f u; linarith [sq_nonneg ‖M.atT (M.t d)-L.atT (L.t d)‖]
  have slope (x y : E) : f x-f y = (M.t x-M.t y)*⟪u,M.v⟫ := by
    unfold f
    rw [← inner_sub_right,sub_sub_sub_cancel_right]
    unfold Axis.atT
    rw [add_sub_add_left_eq_sub,← sub_smul,real_inner_smul_right]
  have z : ⟪u,M.v⟫ = 0 := by
    rcases lt_trichotomy ⟪u,M.v⟫ 0 with neg|eq|pos
    · linarith [slope d c,mul_neg_of_pos_of_neg (sub_pos.mpr mcd.2.2.2) neg]
    · exact eq
    · linarith [slope c a,mul_pos (sub_pos.mpr mac.2.2.2) pos]
  have e := slope c a
  rw [z,mul_zero] at e
  have aa : f a = 0 := by linarith
  have cc : f c = 0 := by linarith
  unfold f u at aa cc
  rw [aa] at ka
  rw [cc] at kc
  have ea : M.atT (M.t a) = L.atT (L.t a) := by
    apply sub_eq_zero.mp; apply norm_eq_zero.mp; nlinarith only [ka]
  have ec : M.atT (M.t c) = L.atT (L.t c) := by
    apply sub_eq_zero.mp; apply norm_eq_zero.mp; nlinarith only [kc]
  unfold Axis.atT at ea ec
  have dir : (M.t c-M.t a) • M.v = (L.t c-L.t a) • L.v := by
    linear_combination (norm := module) ec - ea
  have dot := congrArg (fun v => ⟪v,b-c⟫) dir
  simp only [real_inner_smul_left,← Axis.sub_t] at dot
  linarith [mul_pos (sub_pos.mpr mac.2.2.2) (sub_pos.mpr mb),
    mul_pos (sub_pos.mpr lac.2.2.2) (sub_pos.mpr lb)]
end FourBalls

