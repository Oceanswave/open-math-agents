import DivisorBand
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three PowerfulCRT

def valid (z : Triple) := decide (z.a.p≠2 ∧ z.b.p≠2 ∧ z.c.p≠2 ∧ z.a.p^3∣z.a.lift^4+1 ∧
  z.b.p^3∣z.b.lift^4+1 ∧ z.c.p^3∣z.c.lift^4+1 ∧ (z.a.p^3).Coprime (z.b.p^3) ∧
  (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*H^2<z.d^3) && !(z.rs.any (scan z.d z.d))

theorem sound {z : Triple} (a : z.a.p.Prime) (b : z.b.p.Prime) (c : z.c.p.Prime) (ok : valid z=true) :
    Excludes z.d z.d := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨a2,b2,c2,al,bl,cl,ab,ac,big⟩,checked⟩:=ok
  have A:=z.a.cover (decide_eq_true ⟨a,a2,al⟩)
  have B:=z.b.cover (decide_eq_true ⟨b,b2,bl⟩)
  have C:=z.c.cover (decide_eq_true ⟨c,c2,cl⟩)
  have vis:=compose_cover (mul_pos (pow_pos a.pos 3) (pow_pos b.pos 3)) (pow_pos c.pos 3) ac
    (compose_cover (pow_pos a.pos _) (pow_pos b.pos _) ab A B) C
  apply exclude_modulus (Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos) big _ checked
  simpa only [Triple.d,mul_pow,Triple.rs] using vis

def test (as_ : List RootData) (c : RootData) (d v : ℕ) :=
  if 1<v ∧ v<d ∧ v∣d then true else as_.all fun a=>
    let z : Triple:=⟨a,c,⟨d,v⟩,[]⟩
    if 4578170<z.d ∧ z.d%16=1 then valid z else true

def band (as_ : List RootData) (c : RootData) (base : ℕ) (vs : List ℕ) :=
  vs.zipIdx.all fun (v,i)=>test as_ c (8*(base+i)+1) v

theorem at_band {as_ : List RootData} {c : RootData} {base d : ℕ} {vs : List ℕ}
    (ok : band as_ c base vs=true) {a : RootData} (mem : a∈as_) (ap : a.p.Prime) (cp : c.p.Prime)
    (dp : d.Prime) (dm : d%8=1) (lo : base≤d/8) (hi : d/8<base+vs.length)
    (big : 4578170<a.p*c.p*d) (mod : (a.p*c.p*d)%16=1) : Excludes (a.p*c.p*d) (a.p*c.p*d) := by
  let i:=d/8-base
  have l : i<vs.length:=by dsimp [i];omega
  have row : (vs[i],i)∈vs.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem l)
  have g:=List.all_eq_true.mp ok _ row
  change test as_ c (8*(base+i)+1) vs[i]=true at g
  rw [show 8*(base+i)+1=d by dsimp [i];omega] at g
  have no : ¬(1<vs[i] ∧ vs[i]<d ∧ vs[i]∣d) := by
    rintro ⟨pos,less,dv⟩
    rcases (Nat.dvd_prime dp).mp dv with h|h <;> omega
  simp only [test,if_neg no] at g
  have f:=List.all_eq_true.mp g a mem
  let z : Triple:=⟨a,c,⟨d,vs[i]⟩,[]⟩
  change (if 4578170<z.d ∧ z.d%16=1 then valid z else true)=true at f
  have cond : 4578170<z.d ∧ z.d%16=1:=⟨big,mod⟩
  exact sound (z:=z) ap cp dp (by simpa only [if_pos cond] using f)
end PowerfulEuclid.PrimeFactorBound.TightTriple

