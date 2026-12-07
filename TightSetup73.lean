import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor73 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩]
def middle73 : RootData := ⟨73,91625⟩
private theorem allA73 : ∀ a : Fin 73, a.val.Prime → a.val%8=1 → a.val∈asFor73.map RootData.p := by decide +kernel
theorem lookup73 {a : ℕ} (less : a<73) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor73,A.p=a := List.mem_map.mp (allA73 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
