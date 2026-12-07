import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor137 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩]
def middle137 : RootData := ⟨137,1992655⟩
private theorem allA137 : ∀ a : Fin 137, a.val.Prime → a.val%8=1 → a.val∈asFor137.map RootData.p := by decide +kernel
theorem lookup137 {a : ℕ} (less : a<137) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor137,A.p=a := List.mem_map.mp (allA137 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
