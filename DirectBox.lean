import DirectFactor
namespace PowerfulEuclid.Cube.Sieve.Direct
open PowerfulEuclid.Three PowerfulCRT

def sample (P D : ℕ) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  if x < y && x.Coprime y then
    let z:=x^4+y^4
    if z < cap then
      let q:=z/(D^3)
      if q % 8 = 2 then false else
        let g:=guard P q
        if g≤1 then false else factorScan q 128 g
    else false
  else false

def frameSearch (P D : ℕ) (f : Frame) :=
  let L : ℤ := if f.s=1 then 1 else -(H:ℤ)
  let R : ℤ := if f.s=1 then H else -1
  (denominators (D^3) H L R f.a f.u).any fun n =>
    (numerators H L R f.a f.b f.u f.v n).any fun m => sample P D f m n

def checkSlope (P D : ℕ) (t : ℕ) :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameSearch P D f

private theorem square_mod (k : ℕ) : (k^2)%8 ≠ 2 := by
  have table : ∀ v : Fin 8, (v.val^2)%8 ≠ 2 := by decide
  rw [Nat.pow_mod k]; exact table ⟨k%8,Nat.mod_lt _ (by decide)⟩

theorem certify {P D : ℕ} (safe : Squarefree P) (includes : ∀ e : ℕ, e.Prime → e%8=1 → e≤600000 → e∣P) {roots : List ℕ} (large : H < D^3) (lower : 50500 ≤ D)
    (complete : Covers (D^3) roots) (checked : roots.any (checkSlope P D)=false) : Goal D := by
  intro e k x y prime mod bound xp xy yp cop eq capv
  have pos : 0 < D := by omega
  have small : e ≤ 600000 := by
    by_contra! bad
    have v := Nat.mul_le_mul lower bad
    omega
  have base : 0 < D^3 := pow_pos pos _
  have eq' : x^4+y^4=D^3*(e^3*k^2) := by rw [eq,mul_pow,Nat.mul_assoc]
  obtain ⟨t,ht,root,line⟩ := PowerfulLattice.fourth_root_slope base cop (show D^3∣x^4+y^4 from ⟨_,eq'⟩)
  have listed := complete t root
  rw [Nat.mod_eq_of_lt ht] at listed
  have clear : checkSlope P D t=false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp checked) _ listed)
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
    have gd := guarded (q:=e^3*k^2) safe prime (includes e prime mod small) rfl
    have gt : ¬guard P (e^3*k^2) ≤ 1 := by
      have ge := Nat.le_of_dvd (Nat.pos_of_ne_zero gd.2) gd.1
      have ep := prime.two_le
      omega
    have nz : 0 < e^3*k^2 := by
      by_contra! bad
      have zero : e^3*k^2=0 := by omega
      rw [zero,mul_zero] at eq'
      have xp4 : 0<x^4 := pow_pos xp _
      omega
    have gv := guard_le (P:=P) nz
    have sm : e^3*k^2<cap := value ▸ ((Nat.div_le_self _ _).trans_lt capv)
    have limit : cap<2^128 := by decide
    have found_ := scan_sound (q:=e^3*k^2) prime rfl 128 _ gd.1 (Nat.pos_of_ne_zero gd.2) (gv.trans_lt (sm.trans limit))
    have exact_ : sample P D f m n=true := by
      simp only [sample,←px,yy,Int.toNat_natCast,xy,decide_eq_true cop,decide_true,Bool.and_self,ite_true,capv,value,mod8,if_false,gt]
      exact found_
    have pass : frameSearch P D f=true :=
      List.any_eq_true.mpr ⟨n,hn,List.any_eq_true.mpr ⟨m,hm,exact_⟩⟩
    simp [checkSlope,found,pass] at clear
end PowerfulEuclid.Cube.Sieve.Direct

