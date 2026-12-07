import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor41 : List RootData := [⟨17,4514⟩]
def middle41 : RootData := ⟨41,22629⟩
private theorem allA41 : ∀ a : Fin 41, a.val.Prime → a.val%8=1 → a.val∈asFor41.map RootData.p := by decide +kernel
theorem lookup41 {a : ℕ} (less : a<41) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor41,A.p=a := List.mem_map.mp (allA41 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
