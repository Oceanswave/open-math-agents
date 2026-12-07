import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor241 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩]
def middle241 : RootData := ⟨241,470221⟩
private theorem allA241 : ∀ a : Fin 241, a.val.Prime → a.val%8=1 → a.val∈asFor241.map RootData.p := by decide +kernel
theorem lookup241 {a : ℕ} (less : a<241) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor241,A.p=a := List.mem_map.mp (allA241 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
