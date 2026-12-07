import DirectBox
import SmallComplement
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
open PowerfulEuclid.Three PowerfulCRT PowerfulEuclid.Cube PowerfulEuclid.Cube.Sieve
def ExcludesThrough (C D : ℕ) := ∀ e k x y : ℕ, e.Prime → e%8=1 → e≤C → k^2%8=1 → 0<x → x<y → y≤1325648472 → x.Coprime y → x^4+y^4=(D*e)^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False
def sample (P D : ℕ) (f : Frame) (m n : ℤ) : Bool :=
  let x := (m*f.a+n*f.b).toNat
  let y := (f.s*(m*f.u-n*f.v)).toNat
  if x < y && x.Coprime y then
    let z:=x^4+y^4
    if z < cap then
      let q:=z/(D^3)
      if q % 8 ≠ 1 then false else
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

theorem certify {C P D : ℕ} (safe : Squarefree P) (includes : ∀ e : ℕ, e.Prime → e%8=1 → e≤C → e∣P) {roots : List ℕ} (large : H < D^3)
    (complete : Covers (D^3) roots) (checked : roots.any (checkSlope P D)=false) : ExcludesThrough C D := by
  intro e k x y prime mod bound odd xp xy yp cop eq capv
  change x^4+y^4<cap at capv
  have base : 0<D^3:=(Nat.zero_le _).trans_lt large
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
    have mod8 : (e^3*k^2)%8=1 := by rw [Nat.mul_mod,Nat.pow_mod e,mod,odd]
    have gd := guarded (q:=e^3*k^2) safe prime (includes e prime mod bound) rfl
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
      simp only [sample,←px,yy,Int.toNat_natCast,xy,decide_eq_true cop,decide_true,Bool.and_self,ite_true,capv,value,mod8,ne_eq,not_true_eq_false,if_false,gt]
      exact found_
    have pass : frameSearch P D f=true :=
      List.any_eq_true.mpr ⟨n,hn,List.any_eq_true.mpr ⟨m,hm,exact_⟩⟩
    simp [checkSlope,found,pass] at clear

def entry (M p v : ℕ) := if 1<v ∧ v<p ∧ v∣p then true else
  let root : RootData:=⟨p,v⟩
  decide (p≠2 ∧ p^3∣v^4+1 ∧ H<p^3) && !(root.rs.any (checkSlope M p))

theorem entry_sound {C M p v : ℕ} (safe : Squarefree M) (allp : ∀ e : ℕ,e.Prime → e%8=1 → e≤C → e∣M)
    (pr : p.Prime) (ok : entry M p v=true) : ExcludesThrough C p := by
  have no : ¬(1<v ∧ v<p ∧ v∣p) := by
    rintro ⟨l,h,dv⟩
    rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
  simp only [entry,if_neg no,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  let r : RootData:=⟨p,v⟩
  exact certify safe allp ok.1.2.2 (r.cover (decide_eq_true ⟨pr,ok.1.1,ok.1.2.1⟩)) ok.2
def band (M base : ℕ) (vs : List ℕ) := vs.zipIdx.all fun (v,i)=>entry M (8*(base+i)+1) v

theorem from_band {C M base p : ℕ} {vs : List ℕ} (safe : Squarefree M)
    (allp : ∀ e : ℕ,e.Prime → e%8=1 → e≤C → e∣M) (pass : band M base vs=true)
    (pr : p.Prime) (mod : p%8=1) (lo : base≤p/8) (hi : p/8<base+vs.length) : ExcludesThrough C p := by
  let i:=p/8-base
  have fit : i<vs.length:=by dsimp [i];omega
  have mem : (vs[i],i)∈vs.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fit)
  have ok:=List.all_eq_true.mp pass _ mem
  change entry M (8*(base+i)+1) vs[i]=true at ok
  rw [show 8*(base+i)+1=p by dsimp [i];omega] at ok
  exact entry_sound safe allp pr ok

end PowerfulEuclid.PrimeFactorBound.ComplementSquare
