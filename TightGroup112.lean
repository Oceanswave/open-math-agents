import TightMiddle929
import TightMiddle937
import TightMiddle953
import TightMiddle977
import TightMiddle1009
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup112 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 112≤c/8) (hi : c/8<128) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-112,by omega⟩
  let witnesses : Array ℕ:=#[3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3]
  have tab : ∀ j : Fin 16,let z:=8*(112+j.val)+1;let w:=witnesses[j.val]!;z∈([929,937,953,977,1009] : List ℕ) ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
  have row : ∀ j : Fin 16, (8*(112+j.val)+1).Prime → (8*(112+j.val)+1)∈([929,937,953,977,1009] : List ℕ):=by
    intro t pt
    rcases tab t with yes|one|⟨lo,hi,dv⟩
    · exact yes
    · exact (pt.ne_one one).elim
    · rcases (Nat.dvd_prime pt).mp dv with a|b <;> omega
  have back : 8*(112+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([929,937,953,977,1009] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact middle_rule929 ac cd ap am dp dm small big shape
  · exact middle_rule937 ac cd ap am dp dm small big shape
  · exact middle_rule953 ac cd ap am dp dm small big shape
  · exact middle_rule977 ac cd ap am dp dm small big shape
  · exact middle_rule1009 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
