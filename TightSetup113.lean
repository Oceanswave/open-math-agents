import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor113 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩]
def middle113 : RootData := ⟨113,823562⟩
private theorem allA113 : ∀ a : Fin 113, a.val.Prime → a.val%8=1 → a.val∈asFor113.map RootData.p := by decide +kernel
theorem lookup113 {a : ℕ} (less : a<113) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor113,A.p=a := List.mem_map.mp (allA113 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
