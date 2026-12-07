import TightMiddle521
import TightMiddle569
import TightMiddle577
import TightMiddle593
import TightMiddle601
import TightMiddle617
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup64 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 64≤c/8) (hi : c/8<80) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-64,by omega⟩
  let witnesses : Array ℕ:=#[3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3]
  have tab : ∀ j : Fin 16,let z:=8*(64+j.val)+1;let w:=witnesses[j.val]!;z∈([521,569,577,593,601,617] : List ℕ) ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
  have row : ∀ j : Fin 16, (8*(64+j.val)+1).Prime → (8*(64+j.val)+1)∈([521,569,577,593,601,617] : List ℕ):=by
    intro t pt
    rcases tab t with yes|one|⟨lo,hi,dv⟩
    · exact yes
    · exact (pt.ne_one one).elim
    · rcases (Nat.dvd_prime pt).mp dv with a|b <;> omega
  have back : 8*(64+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([521,569,577,593,601,617] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact middle_rule521 ac cd ap am dp dm small big shape
  · exact middle_rule569 ac cd ap am dp dm small big shape
  · exact middle_rule577 ac cd ap am dp dm small big shape
  · exact middle_rule593 ac cd ap am dp dm small big shape
  · exact middle_rule601 ac cd ap am dp dm small big shape
  · exact middle_rule617 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
