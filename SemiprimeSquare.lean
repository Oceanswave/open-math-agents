import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three PowerfulCRT

def twoTest (a c : RootData) :=
  let D:=a.p*c.p
  let roots:=compose (a.p^3) (c.p^3) a.rs c.rs
  decide (a.p≠2 ∧ c.p≠2 ∧ a.p^3∣a.lift^4+1 ∧ c.p^3∣c.lift^4+1 ∧ a.p.Coprime c.p ∧ H<D^3) &&
    !(roots.any (checkSlope D))

theorem two_sound {a c : RootData} (ap : a.p.Prime) (cp : c.p.Prime) (pass : twoTest a c=true) :
    SquareGoal (a.p*c.p) := by
  simp only [twoTest,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
  obtain ⟨⟨a2,c2,ra,rc,co,size⟩,tests⟩:=pass
  apply certify size _ tests
  rw [mul_pow]
  exact compose_cover (pow_pos ap.pos _) (pow_pos cp.pos _) ((co.pow_left _).pow_right _)
    (a.cover (decide_eq_true ⟨ap,a2,ra⟩)) (c.cover (decide_eq_true ⟨cp,c2,rc⟩))

def tryTwo (a : RootData) (q v : ℕ) := if (a.p*q)%16≠1 ∨ q≤a.p then true
  else if 1<v ∧ v<q ∧ v∣q then true else twoTest a ⟨q,v⟩

def twoBand (a : RootData) (base : ℕ) (vs : List ℕ) :=
  vs.zipIdx.all fun (v,i)=>tryTwo a (8*(base+i)+1) v

theorem twoBand_sound {a : RootData} {base q : ℕ} {vs : List ℕ}
    (ok : twoBand a base vs=true) (ap : a.p.Prime) (qp : q.Prime) (qm : q%8=1) (lt : a.p<q)
    (shape : (a.p*q)%16=1) (lo : base≤q/8) (hi : q/8<base+vs.length) : SquareGoal (a.p*q) := by
  let i:=q/8-base
  have fit : i<vs.length:=by dsimp [i];omega
  have mem : (vs[i],i)∈vs.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fit)
  have yes:=List.all_eq_true.mp ok _ mem
  change tryTwo a (8*(base+i)+1) vs[i]=true at yes
  rw [show 8*(base+i)+1=q by dsimp [i];omega] at yes
  have no : ¬(1<vs[i] ∧ vs[i]<q ∧ vs[i]∣q) := by
    rintro ⟨l,h,d⟩
    rcases (Nat.dvd_prime qp).mp d with e|e <;> omega
  have active : ¬((a.p*q)%16≠1 ∨ q≤a.p):=by omega
  simp only [tryTwo,if_neg active,if_neg no] at yes
  exact two_sound (c:=⟨q,vs[i]⟩) ap qp yes
end PowerfulEuclid.Cube.Primitive

