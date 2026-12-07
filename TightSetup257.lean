import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor257 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩]
def middle257 : RootData := ⟨257,2786458⟩
private theorem allA257 : ∀ a : Fin 257, a.val.Prime → a.val%8=1 → a.val∈asFor257.map RootData.p := by decide +kernel
theorem lookup257 {a : ℕ} (less : a<257) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor257,A.p=a := List.mem_map.mp (allA257 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
