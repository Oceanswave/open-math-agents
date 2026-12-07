import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor97 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩]
def middle97 : RootData := ⟨97,391944⟩
private theorem allA97 : ∀ a : Fin 97, a.val.Prime → a.val%8=1 → a.val∈asFor97.map RootData.p := by decide +kernel
theorem lookup97 {a : ℕ} (less : a<97) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor97,A.p=a := List.mem_map.mp (allA97 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
