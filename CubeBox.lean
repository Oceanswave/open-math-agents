import CubeTree
import SmallCheck
namespace PowerfulEuclid.Cube
open PowerfulEuclid.Three PowerfulCRT

def cap := 3088257489493360278725196965477359217
def H := 1325648472

def sample (D : ℕ) (tree : Tree) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  if x < y && x.Coprime y then
    let z:=x^4+y^4
    if z < cap then
      let q:=z/(D^3)
      if q % 8 = 2 then false else walk q q tree
    else false
  else false

def frameSearch (D : ℕ) (tree : Tree) (f : Frame) :=
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  (denominators (D^3) H L R f.a f.u).any fun n =>
    (numerators H L R f.a f.b f.u f.v n).any fun m => sample D tree f m n

def checkSlope (D : ℕ) (tree : Tree) (t : ℕ) :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameSearch D tree f

private theorem square_mod (k : ℕ) : (k^2)%8 ≠ 2 := by
  have table : ∀ v : Fin 8, (v.val^2)%8 ≠ 2 := by decide
  rw [Nat.pow_mod k]; exact table ⟨k%8,Nat.mod_lt _ (by decide)⟩

def Goal (D : ℕ) : Prop := ∀ e k x y : ℕ, e.Prime → e%8=1 → D*e ≤ 30071232849 →
  0 < x → x < y → y ≤ H → x.Coprime y → x^4+y^4=(D*e)^3*k^2 → x^4+y^4 < cap → False

def searchTree (D : ℕ) := build (30071232849/D) 17 0

theorem certify {D : ℕ} {roots : List ℕ} (large : H < D^3) (lower : 50000 ≤ D)
    (complete : Covers (D^3) roots) (checked : roots.any (checkSlope D (searchTree D))=false) : Goal D := by
  intro e k x y prime mod bound xp xy yp cop eq capv
  have pos : 0 < D := by omega
  have ehi : e ≤ 30071232849/D := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using bound)
  have small : e < 1000000 := by
    by_contra! bad
    have v := Nat.mul_le_mul lower bad
    omega
  have base : 0 < D^3 := pow_pos pos _
  have he : (searchTree D).contains e := inside prime (i:=e/8) (by omega) ehi 17 0 (by omega) (by norm_num;omega)
  have eq' : x^4+y^4=D^3*(e^3*k^2) := by rw [eq,mul_pow,Nat.mul_assoc]
  obtain ⟨t,ht,root,line⟩ := PowerfulLattice.fourth_root_slope base cop (show D^3∣x^4+y^4 from ⟨_,eq'⟩)
  have listed := complete t root
  rw [Nat.mod_eq_of_lt ht] at listed
  have clear : checkSlope D (searchTree D) t=false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp checked) _ listed)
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
    have value : (x^4+y^4)/D^3=e^3*k^2 := by rw [eq',Nat.mul_div_cancel_left _ base]
    have mod8 : (e^3*k^2)%8 ≠ 2 := by
      simpa only [Nat.mul_mod (e^3),Nat.pow_mod e,mod,one_pow,Nat.one_mod,one_mul,Nat.mod_mod] using square_mod k
    have divisor : e ∣ e^3*k^2 := (dvd_pow_self _ (by decide : 3≠0)).trans (dvd_mul_right _ _)
    have found_ := hit (m:=e^3*k^2) prime.one_lt rfl divisor he
    have exact_ : sample D (searchTree D) f m n=true := by
      simp only [sample,←px,yy,Int.toNat_natCast,xy,decide_eq_true cop,decide_true,Bool.and_self,ite_true,capv,value,mod8,if_false]
      exact found_
    have pass : frameSearch D (searchTree D) f=true :=
      List.any_eq_true.mpr ⟨n,hn,List.any_eq_true.mpr ⟨m,hm,exact_⟩⟩
    simp [checkSlope,found,pass] at clear
end PowerfulEuclid.Cube

