import DivisorBand
import DirectFactor
import GcdPrime
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
open PowerfulEuclid.Three PowerfulCRT PowerfulEuclid.Cube.Sieve

def modulus : ℕ := 0x64dbe80255ef663cd82863e0715b56147dc101b8e47e88c49b3d2808dadf9eb6fca89f32304aa90056e179d4f06f8cd4c16c00255c84cb5dfcc0ec1c87616e496be13ea0335d4e05ca7ad005bed6d4e48b273d3d752c5b17210aaca0fcec0f14707d6432f55a2fb95be725738f4d9d5a9d6814361307b1f4166c2f489369d3cdb20b703ffdceee71fbadbb952164c308bdf9bfec925f5969f8cfdccb7aa28ee5feb6be7c0529946205637e63fb9
set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem exact_modulus : product 9 0=modulus := (fast_exact 9 0).symm.trans (by decide +kernel)
private theorem sf : Squarefree modulus := exact_modulus ▸ square_free 9 0
private theorem includes {e : ℕ} (pr : e.Prime) (md : e%8=1) (bound : e≤4096) : e∣modulus := by
  rw [←exact_modulus,divisor pr]
  exact ⟨by omega,e/8,by omega,by omega,by omega⟩

def ExcludesPrime (D : ℕ) := ∀ e k x y : ℕ, e.Prime → e%8=1 → e≤4096 → 0<x → x<y → y≤H → x.Coprime y →
  x^4+y^4=(D*e)^3*k^2 → x^4+y^4<N → False

def testSlope (D t : ℕ) : Bool :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none=>true
  | some f=>if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u then
      let v:=f.a^4+f.u^4
      if v<N then
        let q:=v/D^3
        factorScan q 128 (guard modulus q)
      else false
    else false

private theorem sound_mod {D : ℕ} {rs : List ℕ} (pos : 0<D) (big : 2*H^2<D^3) (cover : Covers (D^3) rs)
    (ok : rs.any (testSlope D)=false) : ExcludesPrime D := by
  intro e k x y prime md cap xp xy yp cop eq bound
  have larger : H<D^3 := (show H≤2*H^2 by decide).trans_lt big
  have z : x^4+y^4=D^3*(e^3*k^2) := by rw [eq,mul_pow,Nat.mul_assoc]
  have div : D^3∣x^4+y^4 := ⟨_,z⟩
  obtain ⟨t,member,sg,ax,uy⟩:=all_large larger big cover div cop ⟨xp,xy.le.trans yp⟩ ⟨xp.trans xy,yp⟩
  have no : testSlope D t=false:=Bool.eq_false_iff.mpr (List.any_eq_false.mp ok t member)
  cases hit : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none=>simp [testSlope,hit] at no
  | some f=>
    rw [descend_correct _ _ _ hit] at sg ax uy
    let q:=(x^4+y^4)/D^3
    have qval : q=e^3*k^2 := by dsimp [q];rw [z,Nat.mul_div_cancel_left _ (pow_pos pos _)]
    have qpos : 0<q := by
      have kk : 0<k := by by_contra! bad;simp [show k=0 by omega] at eq;nlinarith [Nat.pow_pos xp (n:=4)]
      exact qval ▸ Nat.mul_pos (pow_pos prime.pos _) (pow_pos kk _)
    obtain ⟨dv,nz⟩:=guarded sf prime (includes prime md cap) qval
    have qbound : q<N := (Nat.div_le_self _ _).trans_lt bound
    have gs : guard modulus q<2^128 := (guard_le qpos).trans_lt (qbound.trans (by decide))
    have yes:=scan_sound prime qval 128 _ dv (Nat.pos_of_ne_zero nz) gs
    simp [testSlope,hit,←ax,←uy,sg,xp,xy,yp,bound] at no
    exact Bool.false_ne_true ((no cop).symm.trans yes)

def pair (a c : RootData) :=
  let D:=a.p*c.p
  let roots:=compose (a.p^3) (c.p^3) a.rs c.rs
  decide (a.p≠2 ∧ c.p≠2 ∧ a.p^3∣a.lift^4+1 ∧ c.p^3∣c.lift^4+1 ∧ a.p.Coprime c.p ∧ 2*H^2<D^3) &&
    !(roots.any (testSlope D))

theorem pair_sound {a c : RootData} (ap : a.p.Prime) (cp : c.p.Prime) (tested : pair a c=true) : ExcludesPrime (a.p*c.p) := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at tested
  obtain ⟨⟨a2,c2,al,cl,co,big⟩,clear⟩:=tested
  apply sound_mod (Nat.mul_pos ap.pos cp.pos) big _ clear
  rw [Nat.mul_pow]
  exact compose_cover (pow_pos ap.pos _) (pow_pos cp.pos _) ((co.pow_left _).pow_right _)
    (a.cover (decide_eq_true ⟨ap,a2,al⟩)) (c.cover (decide_eq_true ⟨cp,c2,cl⟩))

def withFactor (a : RootData) (q v : ℕ) := if 1<v ∧ v<q ∧ v∣q then true else pair a ⟨q,v⟩

def pairBand (a : RootData) (base : ℕ) (vs : List ℕ) :=
  vs.zipIdx.all fun (v,i)=>withFactor a (8*(base+i)+1) v

theorem in_pair_band {base q : ℕ} {a : RootData} {vs : List ℕ} (passed : pairBand a base vs=true)
    (first : a.p.Prime) (prime : q.Prime) (mod : q%8=1) (lo : base≤q/8) (hi : q/8<base+vs.length) : ExcludesPrime (a.p*q) := by
  let i:=q/8-base
  have il : i<vs.length:=by dsimp [i];omega
  have member : (vs[i],i)∈vs.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem il)
  have eq : 8*(base+i)+1=q := by dsimp [i];omega
  have ok:=List.all_eq_true.mp passed _ member
  change withFactor a (8*(base+i)+1) vs[i]=true at ok
  rw [eq] at ok
  have no : ¬(1<vs[i] ∧ vs[i]<q ∧ vs[i]∣q) := by
    rintro ⟨x,y,dvd⟩
    rcases (Nat.dvd_prime prime).mp dvd with h|h <;> omega
  simp only [withFactor,if_neg no] at ok
  exact pair_sound first prime ok
end PowerfulEuclid.PrimeFactorBound.SmallComplement
