import TightMiddle257
import TightMiddle281
import TightMiddle313
import TightMiddle337
import TightMiddle353
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup32 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 32≤c/8) (hi : c/8<48) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-32,by omega⟩
  have row : ∀ j : Fin 16, (8*(32+j.val)+1).Prime → (8*(32+j.val)+1)∈([257,281,313,337,353] : List ℕ) := by decide +kernel
  have back : 8*(32+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([257,281,313,337,353] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact middle_rule257 ac cd ap am dp dm small big shape
  · exact middle_rule281 ac cd ap am dp dm small big shape
  · exact middle_rule313 ac cd ap am dp dm small big shape
  · exact middle_rule337 ac cd ap am dp dm small big shape
  · exact middle_rule353 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
