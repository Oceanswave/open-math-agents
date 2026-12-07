import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor233 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩]
def middle233 : RootData := ⟨233,1620736⟩
private theorem allA233 : ∀ a : Fin 233, a.val.Prime → a.val%8=1 → a.val∈asFor233.map RootData.p := by decide +kernel
theorem lookup233 {a : ℕ} (less : a<233) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor233,A.p=a := List.mem_map.mp (allA233 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
