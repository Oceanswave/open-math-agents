import Mathlib

/-! A cone subdivision certificate for homogeneous quartics in three nonnegative variables. -/
namespace PascalQuartic

structure Quartic where
  k400 : ℤ
  k310 : ℤ
  k301 : ℤ
  k220 : ℤ
  k211 : ℤ
  k202 : ℤ
  k130 : ℤ
  k121 : ℤ
  k112 : ℤ
  k103 : ℤ
  k040 : ℤ
  k031 : ℤ
  k022 : ℤ
  k013 : ℤ
  k004 : ℤ

def Quartic.val (q : Quartic) (x y z : ℝ) : ℝ :=
  (q.k400:ℝ)*x^4 +
  (q.k310:ℝ)*x^3*y +
  (q.k301:ℝ)*x^3*z +
  (q.k220:ℝ)*x^2*y^2 +
  (q.k211:ℝ)*x^2*y*z +
  (q.k202:ℝ)*x^2*z^2 +
  (q.k130:ℝ)*x*y^3 +
  (q.k121:ℝ)*x*y^2*z +
  (q.k112:ℝ)*x*y*z^2 +
  (q.k103:ℝ)*x*z^3 +
  (q.k040:ℝ)*y^4 +
  (q.k031:ℝ)*y^3*z +
  (q.k022:ℝ)*y^2*z^2 +
  (q.k013:ℝ)*y*z^3 +
  (q.k004:ℝ)*z^4

def Quartic.nonneg (q : Quartic) : Bool :=
  (0 ≤ q.k400) && (0 ≤ q.k310) && (0 ≤ q.k301) && (0 ≤ q.k220) && (0 ≤ q.k211) && (0 ≤ q.k202) && (0 ≤ q.k130) && (0 ≤ q.k121) && (0 ≤ q.k112) && (0 ≤ q.k103) && (0 ≤ q.k040) && (0 ≤ q.k031) && (0 ≤ q.k022) && (0 ≤ q.k013) && (0 ≤ q.k004)

def Quartic.swap (q : Quartic) : Quartic :=
  ⟨q.k040, q.k130, q.k031, q.k220, q.k121, q.k022, q.k310, q.k211, q.k112, q.k013, q.k400, q.k301, q.k202, q.k103, q.k004⟩

def Quartic.cycle (q : Quartic) : Quartic :=
  ⟨q.k040, q.k031, q.k130, q.k022, q.k121, q.k220, q.k013, q.k112, q.k211, q.k310, q.k004, q.k103, q.k202, q.k301, q.k400⟩

def Quartic.shift (q : Quartic) : Quartic :=
  ⟨q.k400,
   4*q.k400+q.k310,
   q.k301,
   6*q.k400+3*q.k310+q.k220,
   3*q.k301+q.k211,
   q.k202,
   4*q.k400+3*q.k310+2*q.k220+q.k130,
   3*q.k301+2*q.k211+q.k121,
   2*q.k202+q.k112,
   q.k103,
   q.k400+q.k310+q.k220+q.k130+q.k040,
   q.k301+q.k211+q.k121+q.k031,
   q.k202+q.k112+q.k022,
   q.k103+q.k013,
   q.k004⟩

theorem Quartic.swap_val (q : Quartic) (x y z : ℝ) :
    q.swap.val x y z = q.val y x z := by
  simp only [Quartic.val,Quartic.swap]
  push_cast
  ring

theorem Quartic.cycle_val (q : Quartic) (x y z : ℝ) :
    q.cycle.val x y z = q.val z x y := by
  simp only [Quartic.val,Quartic.cycle]
  push_cast
  ring

theorem Quartic.shift_val (q : Quartic) (x y z : ℝ) :
    q.shift.val x y z = q.val (x+y) y z := by
  simp only [Quartic.val,Quartic.shift]
  push_cast
  ring

theorem Quartic.leaf_sound (q : Quartic) (hc : q.nonneg=true) {x y z : ℝ}
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0 ≤ q.val x y z := by
  simp [Quartic.nonneg,and_assoc] at hc
  rcases hc with ⟨hk400,hk310,hk301,hk220,hk211,hk202,hk130,hk121,hk112,hk103,hk040,hk031,hk022,hk013,hk004⟩
  unfold Quartic.val
  positivity

inductive Tree
  | leaf
  | cycle (child : Tree)
  | split (left right : Tree)

def Tree.check : Tree → Quartic → Bool
  | .leaf,q => q.nonneg
  | .cycle child,q => child.check q.cycle
  | .split l r,q => l.check q.shift && r.check q.swap.shift

theorem Tree.sound (t : Tree) (q : Quartic) (hc : t.check q=true)
    {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) : 0≤q.val x y z := by
  induction t generalizing q x y z with
  | leaf => exact q.leaf_sound hc hx hy hz
  | cycle child ih => simpa only [Quartic.cycle_val] using ih q.cycle hc hy hz hx
  | split l r ihl ihr =>
    simp only [Tree.check,Bool.and_eq_true] at hc
    obtain ⟨hl,hr⟩ := hc
    rcases le_total y x with h|h
    · have hh := ihl q.shift hl (sub_nonneg.mpr h) hy hz
      simpa only [Quartic.shift_val,sub_add_cancel] using hh
    · have hh := ihr q.swap.shift hr (sub_nonneg.mpr h) hx hz
      simpa only [Quartic.shift_val,Quartic.swap_val,sub_add_cancel] using hh

end PascalQuartic
