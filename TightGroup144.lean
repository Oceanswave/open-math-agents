import TightMiddle1153
import TightMiddle1193
import TightMiddle1201
import TightMiddle1217
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup144 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 144≤c/8) (hi : c/8<155) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 11 := ⟨c/8-144,by omega⟩
  let witnesses : Array ℕ:=#[0,3,7,11,3,0,0,3,0,5,3]
  have tab : ∀ j : Fin 11,let z:=8*(144+j.val)+1;let w:=witnesses[j.val]!;z∈([1153,1193,1201,1217] : List ℕ) ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
  have row : ∀ j : Fin 11, (8*(144+j.val)+1).Prime → (8*(144+j.val)+1)∈([1153,1193,1201,1217] : List ℕ):=by
    intro t pt
    rcases tab t with yes|one|⟨lo,hi,dv⟩
    · exact yes
    · exact (pt.ne_one one).elim
    · rcases (Nat.dvd_prime pt).mp dv with a|b <;> omega
  have back : 8*(144+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([1153,1193,1201,1217] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact middle_rule1153 ac cd ap am dp dm small big shape
  · exact middle_rule1193 ac cd ap am dp dm small big shape
  · exact middle_rule1201 ac cd ap am dp dm small big shape
  · exact middle_rule1217 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
