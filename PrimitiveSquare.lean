import DirectBox
import SmallCheck
import CubeReady
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three PowerfulCRT

def sample (D : ℕ) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  if x < y then
    let z:=x^4+y^4
    let q:=z/D^3
    if q%16=1 && z<cap then decide ((Nat.sqrt q)^2=q ∧ x.Coprime y) else false
  else false

def frameSearch (D : ℕ) (f : Frame) :=
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  (denominators (D^3) H L R f.a f.u).any fun n =>
    (numerators H L R f.a f.b f.u f.v n).any fun m => sample D f m n

def checkSlope (D : ℕ) (t : ℕ) :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameSearch D f

def SquareGoal (D : ℕ) := ∀ k x y : ℕ, k^2%16=1 →
    0<x → x<y → y≤H → x.Coprime y → x^4+y^4=D^3*k^2 → x^4+y^4<cap → False

theorem certify {D : ℕ} {roots : List ℕ} (large : H < D^3)
    (complete : Covers (D^3) roots) (checked : roots.any (checkSlope D)=false) : SquareGoal D := by
  intro k x y odd xp xy yp cop eq capv
  have base : 0 < D^3 := (Nat.zero_le _).trans_lt large
  obtain ⟨t,ht,root,line⟩ := PowerfulLattice.fourth_root_slope base cop (show D^3∣x^4+y^4 from ⟨_,eq⟩)
  have listed := complete t root
  rw [Nat.mod_eq_of_lt ht] at listed
  have clear : checkSlope D t=false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp checked) _ listed)
  cases found : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => simp [checkSlope,found] at clear
  | some f =>
    have frame := descend_correct _ _ _ found
    have sign := (finite_basis large ht).1.sign
    rw [frame] at sign
    obtain ⟨n,hn,m,hm,px,py⟩ := small_coordinates large (xp.trans_le (xy.le.trans yp)) ht root line ⟨xp,xy.le.trans yp⟩ ⟨xp.trans xy,yp⟩
    rw [frame] at hn hm px py
    have yy : f.s*(m*f.u-n*f.v)=y := by
      rw [←py]; rcases sign with a|a <;> simp [a]
    have value : (x^4+y^4)/D^3=k^2 := by rw [eq,Nat.mul_div_cancel_left _ base]
    have exact_ : sample D f m n=true := by
      simp [sample,←px,yy,xy,capv,value,odd]
      exact cop
    have pass : frameSearch D f=true :=
      List.any_eq_true.mpr ⟨n,hn,List.any_eq_true.mpr ⟨m,hm,exact_⟩⟩
    simp [checkSlope,found,pass] at clear
def test (r : Row) :=
  let z:=r.triple
  decide ((z.a.p^3).Coprime (z.b.p^3) ∧ (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ H < z.d^3) &&
    !(z.rs.any (checkSlope z.d))

theorem checked (r : Row) (ok : test r=true) : SquareGoal r.D := by
  obtain ⟨info,pass⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨ab,ac,large⟩:=of_decide_eq_true info
  let z:=r.triple
  have pos (t : CertifiedRoot) : 0 < t.v.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.v.p.Prime ∧ t.v.p≠2 ∧ t.v.p^3∣t.v.lift^4+1) t.correct).1.pos) _
  have vis := compose_cover (mul_pos (pos r.a) (pos r.b)) (pos r.c) ac
    (compose_cover (pos r.a) (pos r.b) ab (r.a.v.cover r.a.correct) (r.b.v.cover r.b.correct)) (r.c.v.cover r.c.correct)
  have all : Covers (z.d^3) z.rs := by simpa only [z,Row.triple,Triple.d,mul_pow,Triple.rs] using vis
  exact certify large all (by simpa [z,Row.D] using pass)
end PowerfulEuclid.Cube.Primitive
