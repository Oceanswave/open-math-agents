import PrimitiveSquare
import DivisorBand
namespace PowerfulEuclid.Cube.Primitive
open PowerfulEuclid.Three PowerfulCRT

def primeEntry (p v : ℕ) := if 1<v ∧ v<p ∧ v∣p then true else
  let r : RootData:=⟨p,v⟩
  decide (p≠2 ∧ p^3∣v^4+1 ∧ H<p^3) && !(r.rs.any (checkSlope p))

theorem primeEntry_sound {p v : ℕ} (pr : p.Prime) (ok : primeEntry p v=true) : SquareGoal p := by
  have no : ¬(1<v ∧ v<p ∧ v∣p) := by
    rintro ⟨lo,hi,dv⟩
    rcases (Nat.dvd_prime pr).mp dv with a|a <;> omega
  simp only [primeEntry,if_neg no,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  let r : RootData:=⟨p,v⟩
  have gen : r.ok=true := decide_eq_true ⟨pr,ok.1.1,ok.1.2.1⟩
  exact certify ok.1.2.2 (r.cover gen) ok.2

def primeBand (base : ℕ) (vs : List ℕ) := vs.zipIdx.all fun (v,i)=>primeEntry (16*(base+i)+1) v

theorem primeBand_sound {base p : ℕ} {vs : List ℕ} (pass : primeBand base vs=true) (pr : p.Prime)
    (md : p%16=1) (lo : base≤p/16) (hi : p/16<base+vs.length) : SquareGoal p := by
  let i:=p/16-base
  have fit : i<vs.length:=by dsimp [i];omega
  have mem : (vs[i],i)∈vs.zipIdx:=List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fit)
  have ok:=List.all_eq_true.mp pass _ mem
  change primeEntry (16*(base+i)+1) vs[i]=true at ok
  rw [show 16*(base+i)+1=p by dsimp [i];omega] at ok
  exact primeEntry_sound pr ok
end PowerfulEuclid.Cube.Primitive

