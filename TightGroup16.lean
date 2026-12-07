import TightMiddle137
import TightMiddle193
import TightMiddle233
import TightMiddle241
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup16 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 16≤c/8) (hi : c/8<32) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-16,by omega⟩
  have row : ∀ j : Fin 16, (8*(16+j.val)+1).Prime → (8*(16+j.val)+1)∈([137,193,233,241] : List ℕ) := by decide +kernel
  have back : 8*(16+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([137,193,233,241] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact middle_rule137 ac cd ap am dp dm small big shape
  · exact middle_rule193 ac cd ap am dp dm small big shape
  · exact middle_rule233 ac cd ap am dp dm small big shape
  · exact middle_rule241 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
