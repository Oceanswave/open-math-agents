import BalancedLatticeBox
import Hensel
namespace PowerfulEuclid.EqualityCase
open PowerfulEuclid.Three
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def minimum : ℕ:=3088257489493360278725196965477359217
def first : ℕ:=427511122
def second : ℕ:=1322049209
def p : ℕ:=338837713
def M : ℕ:=p^2
def height : ℕ:=1325648472
def roots : List ℕ:=[25579076760763499,89231918990306870,81310009365377577,33500986385692792]

private theorem prime271 : Nat.Prime 271:=fromLucas 271 6 [⟨2,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨5,by decide⟩] (by decide +kernel)
private theorem prime95393 : Nat.Prime 95393:=fromLucas 95393 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨11,by decide⟩, ⟨271,prime271⟩] (by decide +kernel)
private theorem prime190787 : Nat.Prime 190787:=fromLucas 190787 2 [⟨2,by decide⟩, ⟨95393,prime95393⟩] (by decide +kernel)
private theorem prime338837713 : Nat.Prime 338837713:=fromLucas 338837713 5 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨37,by decide⟩, ⟨190787,prime190787⟩] (by decide +kernel)

theorem mod_roots {t : ℕ} (ht : t<M) (root : M∣t^4+1) : t∈roots := by
  let r : ZMod (p^2):=25579076760763499
  have z:(t:ZMod (p^2))^4= -1:=by
    have h:=(ZMod.natCast_eq_zero_iff (t^4+1) M).mpr root
    change ((t^4+1:ℕ):ZMod (p^2))=0 at h
    push_cast at h
    linear_combination h
  have prime : p.Prime:=prime338837713
  have ru : r^4= -1:=by decide +kernel
  have eq:=PowerfulHensel.four_roots_prime_power prime (by decide) (by decide : 0<2) z ru
  have tv:(t:ZMod (p^2)).val=t:=by rw [ZMod.val_natCast];exact Nat.mod_eq_of_lt ht
  have a:r.val=25579076760763499:=by decide +kernel
  have b:(-r).val=89231918990306870:=by decide +kernel
  have c:(r^3).val=81310009365377577:=by decide +kernel
  have d:(-(r^3)).val=33500986385692792:=by decide +kernel
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false]
  rcases eq with h|h|h|h
  · exact Or.inl (tv.symm.trans ((congrArg ZMod.val h).trans a))
  · exact Or.inr (Or.inl (tv.symm.trans ((congrArg ZMod.val h).trans b)))
  · exact Or.inr (Or.inr (Or.inl (tv.symm.trans ((congrArg ZMod.val h).trans c))))
  · exact Or.inr (Or.inr (Or.inr (tv.symm.trans ((congrArg ZMod.val h).trans d))))

def allowedPair (f : Frame) (m n : ℤ) : Bool:=
  let x:=(m*f.a+n*f.b).toNat
  let y:=(f.s*(m*f.u-n*f.v)).toNat
  decide (x^4+y^4=minimum → (x=first ∧ y=second) ∨ (x=second ∧ y=first))

def allowedFrame (f : Frame) : Bool:=
  let L : ℤ:=if f.s=1 then 1 else -(height:ℤ)
  let R : ℤ:=if f.s=1 then height else -1
  (denominators M height L R f.a f.u).all fun n=>
    (numerators height L R f.a f.b f.u f.v n).all fun m=>allowedPair f m n

def allowedSlope (t : ℕ) : Bool:=match descend p 96 ⟨M,t,1,0,1⟩ with
  | none=>false
  | some f=>allowedFrame f

theorem equality_pair {x y : ℕ} (xp : 0<x) (yp : 0<y) (cop : x.Coprime y) (eq : x^4+y^4=minimum) :
    (x=first ∧ y=second) ∨ (x=second ∧ y=first) := by
  have bound {a : ℕ} (h:a^4 ≤ minimum) : a ≤ height:=by
    by_contra! large
    have inc:=Nat.pow_le_pow_left (show height+1≤a by omega) 4
    exact (not_le_of_gt (by decide +kernel : minimum<(height+1)^4)) (inc.trans h)
  have xb:=bound (show x^4≤ minimum by omega)
  have yb:=bound (show y^4≤ minimum by omega)
  have div:M∣x^4+y^4:=eq ▸ (by decide +kernel : M∣minimum)
  obtain ⟨t,ht,rt,line⟩:=PowerfulLattice.fourth_root_slope (by decide : 0<M) cop div
  have all_ : roots.all allowedSlope=true:=by decide +kernel
  have checked:=List.all_eq_true.mp all_ t (mod_roots ht rt)
  cases found:descend p 96 ⟨M,t,1,0,1⟩ with
  | none=>simp [allowedSlope,found] at checked
  | some f=>
    have fr:=descend_correct _ _ _ found
    have sign:=(finite_basis (by decide : p<M) ht).1.sign
    rw [fr] at sign
    obtain ⟨n,hn,m,hm,px,py⟩:=balanced_coordinates (by decide : 0<p) (by decide : p<M)
      (by decide : 0<height) ht rt line ⟨xp,xb⟩ ⟨yp,yb⟩
    rw [fr] at hn hm px py
    have yy:f.s*(m*f.u-n*f.v)=y:=by rw [←py];rcases sign with s|s <;> simp [s]
    simp only [allowedSlope,found] at checked
    have valid:=List.all_eq_true.mp (List.all_eq_true.mp checked n hn) m hm
    unfold allowedPair at valid
    rw [←px,yy,Int.toNat_natCast,Int.toNat_natCast] at valid
    exact (of_decide_eq_true valid) eq

private theorem prime97 : Nat.Prime 97:=fromLucas 97 5 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩] (by decide +kernel)
private theorem prime137 : Nat.Prime 137:=fromLucas 137 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨17,by decide⟩] (by decide +kernel)
private theorem prime4624573 : Nat.Prime 4624573:=fromLucas 4624573 2 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨29,by decide⟩, ⟨97,prime97⟩, ⟨137,prime137⟩] (by decide +kernel)
private theorem prime73993169 : Nat.Prime 73993169:=fromLucas 73993169 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨4624573,prime4624573⟩] (by decide +kernel)

theorem primitive_at_minimum {x y : ℕ} (eq : x^4+y^4=minimum) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro r prime rx ry
  have bad:r^4∣minimum:=eq ▸ dvd_add (pow_dvd_pow_of_dvd rx 4) (pow_dvd_pow_of_dvd ry 4)
  have factor : minimum=17^3*73993169^2*338837713^2:=by decide +kernel
  have divides:= (dvd_pow (dvd_refl r) (by decide : (4:ℕ)≠0)).trans bad
  rw [factor] at divides
  rcases prime.dvd_mul.mp divides with firstTwo|end_
  · rcases prime.dvd_mul.mp firstTwo with left|right
    · have rEq: r=17:=(Nat.prime_dvd_prime_iff_eq prime (by decide)).mp (prime.dvd_of_dvd_pow left)
      rw [rEq] at bad;exact (by decide +kernel : ¬17^4∣minimum) bad
    · have rEq: r=73993169:=(Nat.prime_dvd_prime_iff_eq prime prime73993169).mp (prime.dvd_of_dvd_pow right)
      rw [rEq] at bad;exact (by decide +kernel : ¬73993169^4∣minimum) bad
  · have rEq: r=338837713:=(Nat.prime_dvd_prime_iff_eq prime prime338837713).mp (prime.dvd_of_dvd_pow end_)
    rw [rEq] at bad;exact (by decide +kernel : ¬338837713^4∣minimum) bad

theorem representation_iff (x y : ℕ) : x^4+y^4=minimum ↔
    (x=first ∧ y=second) ∨ (x=second ∧ y=first) := by
  constructor
  · intro eq
    have cop:=primitive_at_minimum eq
    have xp:0<x:=by
      by_contra! zero
      have id:x=0:=by omega
      rw [id,Nat.coprime_zero_left] at cop
      rw [id,cop] at eq;norm_num [minimum] at eq
    have yp:0<y:=by
      by_contra! zero
      have id:y=0:=by omega
      rw [id,Nat.coprime_zero_right] at cop
      rw [id,cop] at eq;norm_num [minimum] at eq
    exact equality_pair xp yp cop eq
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide +kernel

#print axioms representation_iff

#print axioms mod_roots
#print axioms equality_pair
end PowerfulEuclid.EqualityCase

