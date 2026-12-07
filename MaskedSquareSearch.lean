import AlignedSquareMasks
import BalancedLatticeBox
open private PowerfulEuclid.span_mem from SmallBox
namespace PowerfulEuclid.Cube.Primitive.Masks
open PowerfulEuclid.Three PowerfulCRT

def search (ps : List ℕ) (D : ℕ) (f : Frame) :=
  let tables:=make ps D f
  let L : ℤ:=if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ:=if f.s=1 then H else -1
  (denominators (D^3) H L R f.a f.u).any fun n=>
    maskedRow tables D f n (max (ceil (1-(f.b:ℤ)*n) f.a) (ceil (L+(f.v:ℤ)*n) f.u))
      (min (((H:ℤ)-f.b*n)/f.a) ((R+(f.v:ℤ)*n)/f.u))

def slope (ps : List ℕ) (D T t : ℕ) := match descend T 96 ⟨D^3,t,1,0,1⟩ with
  | none=>true
  | some f=>search ps D f

theorem certify {ps : List ℕ} {D T : ℕ} {roots : List ℕ} (positive : ∀ p∈ps,0<p)
    (tp : 0<T) (large : T<D^3) (cover : Covers (D^3) roots)
    (clear : roots.any (slope ps D T)=false) : SquareGoal D := by
  intro k x y odd xp xy yp cop eq capv
  have base:=tp.trans large
  obtain ⟨t,ht,root,line⟩:=PowerfulLattice.fourth_root_slope base cop (show D^3∣x^4+y^4 from ⟨_,eq⟩)
  have listed:=cover t root
  rw [Nat.mod_eq_of_lt ht] at listed
  have no : slope ps D T t=false:=Bool.eq_false_iff.mpr ((List.any_eq_false.mp clear) _ listed)
  cases found : descend T 96 ⟨D^3,t,1,0,1⟩ with
  | none=>simp [slope,found] at no
  | some f=>
    have frame:=descend_correct _ _ _ found
    have sign:=(finite_basis large ht).1.sign
    rw [frame] at sign
    obtain ⟨n,hn,m,hm,px,py⟩:=balanced_coordinates tp large (xp.trans_le (xy.le.trans yp)) ht root line ⟨xp,xy.le.trans yp⟩ ⟨xp.trans xy,yp⟩
    rw [frame] at hn hm px py
    have yy : f.s*(m*f.u-n*f.v)=y := by rw [←py];rcases sign with a|a <;> simp [a]
    have formEq : form f m n = (D:ℤ)^3*(k:ℤ)^2 := by
      have z : (m*f.u-n*f.v)^4=(y:ℤ)^4 := by
        rw [←py]
        rcases sign with a|a <;> simp [a] <;> ring
      rw [form,←px,z]
      exact_mod_cast eq
    have valEq : (x^4+y^4)/D^3=k^2:=by rw [eq,Nat.mul_div_cancel_left _ base]
    have hit : sample D f m n=true:=by
      simp [sample,←px,yy,xy,capv,valEq,odd]
      exact cop
    obtain ⟨lo,hi⟩:=PowerfulEuclid.span_mem.mp hm
    have pass : search ps D f=true:=List.any_eq_true.mpr ⟨n,hn,maskedRow_hit positive lo hi formEq hit⟩
    simp [slope,found,pass] at no

def primeTest (ps : List ℕ) (r : RootData) :=
  let T:=(r.p^3).sqrt
  decide (r.p≠2 ∧ r.p^3∣r.lift^4+1 ∧ 0<T ∧ T<r.p^3) && !(r.rs.any (slope ps r.p T))

theorem prime_sound {ps : List ℕ} {r : RootData} (positive : ∀ p∈ps,0<p)
    (prime : r.p.Prime) (checked : primeTest ps r=true) : SquareGoal r.p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at checked
  obtain ⟨⟨odd,lift,tp,lt⟩,no⟩:=checked
  exact certify positive tp lt (r.cover (decide_eq_true ⟨prime,odd,lift⟩)) no
#print axioms prime_sound
end PowerfulEuclid.Cube.Primitive.Masks
