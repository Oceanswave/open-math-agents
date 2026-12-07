import TightMiddle41
import TightMiddle73
import TightMiddle89
import TightMiddle97
import TightMiddle113
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem tightGroup0 {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) (lo : 0≤c/8) (hi : c/8<16) : Excludes (a*c*d) (a*c*d) := by
  let i : Fin 16 := ⟨c/8-0,by omega⟩
  have row : ∀ j : Fin 16, (8*(0+j.val)+1).Prime → (8*(0+j.val)+1)∈([17,41,73,89,97,113] : List ℕ) := by decide +kernel
  have back : 8*(0+i.val)+1=c:=by dsimp [i];omega
  have mem : c∈([17,41,73,89,97,113] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · have forb : ∀ z : Fin 17,z.val.Prime → z.val%8≠1:=by decide +kernel
    exact False.elim (forb ⟨a,ac⟩ ap am)
  · exact middle_rule41 ac cd ap am dp dm small big shape
  · exact middle_rule73 ac cd ap am dp dm small big shape
  · exact middle_rule89 ac cd ap am dp dm small big shape
  · exact middle_rule97 ac cd ap am dp dm small big shape
  · exact middle_rule113 ac cd ap am dp dm small big shape
end PowerfulEuclid.PrimeFactorBound.TightTriple
