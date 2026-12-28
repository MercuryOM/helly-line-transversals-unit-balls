import Mathlib.Tactic.Rify
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace FourBalls.Cert
def D : ℕ := 4294967296

structure Box where
  s : ℕ
  t : ℕ
  v : ℕ
  b : ℕ
  x : ℕ
  X : ℕ
  r : ℕ
  R : ℕ

structure I where
  q : ℕ
  Q : ℕ
  p : ℕ
  a : ℕ
  A : ℕ
  Y : ℕ
  C : ℕ
  Z : ℕ
  H : ℕ
  W : ℕ
  G : ℕ

structure II where
  q : ℕ
  Q : ℕ
  A : ℕ
  C : ℕ
  M : ℕ
  B : ℕ
  J : ℕ

def common (s t x _X r _R q Q A : ℕ) : Bool :=
  ((q == 0) || decide (q*q + t*t ≤ D*D)) &&
  decide (D*D ≤ Q*Q + s*s) &&
  decide (D*D*D*D ≤ A*A*D*D + x*r*x*r)

def checkI (b : Box) (i : I) : Bool :=
  decide (b.t < b.v) || decide (D*D < b.x*b.r) ||
  (common b.s b.t b.x b.X b.r b.R i.q i.Q i.A &&
   (decide (i.Q*i.A*D < b.s*b.x*b.r) ||
    (((i.p == 0) || decide (i.p*i.p + b.b*b.b ≤ D*D)) &&
    ((i.a == 0) || decide (i.a*i.a*D*D + b.X*b.R*b.X*b.R ≤ D*D*D*D)) &&
    decide (D*D ≤ i.Y*i.Y + b.r*b.r) &&
    decide (i.Q*i.A*D ≤ i.C*D*D + b.s*b.x*b.r) &&
    ((i.Z == 0) || decide (i.Z*D + i.Q*b.b ≤ b.s*i.p)) &&
    (decide (i.H ≤ b.s) || decide (i.H ≤ i.q) || decide (i.H ≤ b.v+i.Z) ||
      decide (i.H*D*D + b.b*b.X*b.R + b.X*D*D ≤ i.Z*D*D + i.a*i.p*D)) &&
    ((i.W == 0) || (decide (0 < b.X) && decide (i.W*b.X ≤ i.Z*D)) ||
      (decide (0 < i.p) && decide (i.W*2*i.p*(D+b.t)+b.X*D*D ≤ 2*i.p*D*D))) &&
    ((i.G == 0) || decide (i.G+i.Q ≤ D)) &&
    decide (5*i.Y*D*D + 8*b.R*b.t*i.C < 8*i.H*D*D + 8*b.v*i.G*i.W))))

def checkII (b : Box) (i : II) : Bool :=
  common b.s b.t b.v b.b D D i.q i.Q i.A &&
  (decide (i.Q*i.A < b.s*b.v) ||
   (decide (i.Q*i.A ≤ i.C*D+b.s*b.v) &&
    (decide (i.M ≤ i.q) || decide (i.M ≤ b.s)) &&
    ((i.B == 0) || decide (i.B*b.b + b.t*b.t ≤ i.q*i.q)) &&
    ((i.J == D) ||
      (decide (2*b.t*i.Q*i.A + D*D*b.v ≤ i.J*D*D + 2*b.s*b.s*b.v) &&
       decide (2*b.t*i.Q*i.A + D*D*b.b ≤ i.J*D*D + 2*b.s*b.s*b.b))) &&
    decide (64*b.b*i.J*i.J + 50*b.t*i.C*D < 25*i.B*D*D + 50*i.M*D*D)))

inductive Tree (α : Type) where
 | leaf (i : α)
 | fork (j m : ℕ) (l r : Tree α)

def Box.cut (b : Box) (j m : ℕ) (left : Bool) : Box :=
  match j with
  | 0 => if left then {b with t := m} else {b with s := m}
  | 1 => if left then {b with b := m} else {b with v := m}
  | 2 => if left then {b with X := m} else {b with x := m}
  | _ => if left then {b with R := m} else {b with r := m}

def test {α : Type} (f : Box → α → Bool) (b : Box) : Tree α → Bool
  | .leaf i => f b i
  | .fork j m l r => test f (b.cut j m true) l && test f (b.cut j m false) r
end FourBalls.Cert
