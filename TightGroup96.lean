import TightMiddle769
import TightMiddle809
import TightMiddle857
import TightMiddle881
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup96 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 96≤c/8) (hi : c/8<112) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-96,by omega⟩
  let witnesses : Array ℕ:=#[0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7]
  have tab : ∀ j : Fin 16,let z:=8*(96+j.val)+1;let w:=witnesses[j.val]!;z∈([769,809,857,881] : List ℕ) ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
  have row : ∀ j : Fin 16, (8*(96+j.val)+1).Prime → (8*(96+j.val)+1)∈([769,809,857,881] : List ℕ):=by
    intro t pt
    rcases tab t with yes|one|⟨lo,hi,dv⟩
    · exact yes
    · exact (pt.ne_one one).elim
    · rcases (Nat.dvd_prime pt).mp dv with a|b <;> omega
  have back : 8*(96+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([769,809,857,881] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact middle_rule769 ac cd ap am dp dm small big shape
  · exact middle_rule809 ac cd ap am dp dm small big shape
  · exact middle_rule857 ac cd ap am dp dm small big shape
  · exact middle_rule881 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
