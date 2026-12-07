import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor193 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩]
def middle193 : RootData := ⟨193,1048998⟩
private theorem allA193 : ∀ a : Fin 193, a.val.Prime → a.val%8=1 → a.val∈asFor193.map RootData.p := by decide +kernel
theorem lookup193 {a : ℕ} (less : a<193) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor193,A.p=a := List.mem_map.mp (allA193 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
