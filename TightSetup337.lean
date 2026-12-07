import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor337 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩]
def middle337 : RootData := ⟨337,35979553⟩
private theorem allA337 : ∀ a : Fin 337, a.val.Prime → a.val%8=1 → a.val∈asFor337.map RootData.p := by decide +kernel
theorem lookup337 {a : ℕ} (less : a<337) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor337,A.p=a := List.mem_map.mp (allA337 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
