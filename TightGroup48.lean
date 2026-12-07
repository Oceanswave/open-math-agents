import TightMiddle401
import TightMiddle409
import TightMiddle433
import TightMiddle449
import TightMiddle457
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup48 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 48≤c/8) (hi : c/8<64) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-48,by omega⟩
  have row : ∀ j : Fin 16, (8*(48+j.val)+1).Prime → (8*(48+j.val)+1)∈([401,409,433,449,457] : List ℕ) := by decide +kernel
  have back : 8*(48+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([401,409,433,449,457] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact middle_rule401 ac cd ap am dp dm small big shape
  · exact middle_rule409 ac cd ap am dp dm small big shape
  · exact middle_rule433 ac cd ap am dp dm small big shape
  · exact middle_rule449 ac cd ap am dp dm small big shape
  · exact middle_rule457 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
