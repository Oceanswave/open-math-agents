import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor89 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩]
def middle89 : RootData := ⟨89,270241⟩
private theorem allA89 : ∀ a : Fin 89, a.val.Prime → a.val%8=1 → a.val∈asFor89.map RootData.p := by decide +kernel
theorem lookup89 {a : ℕ} (less : a<89) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor89,A.p=a := List.mem_map.mp (allA89 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
