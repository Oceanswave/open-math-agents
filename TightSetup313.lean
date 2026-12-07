import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor313 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩]
def middle313 : RootData := ⟨313,17624592⟩
private theorem allA313 : ∀ a : Fin 313, a.val.Prime → a.val%8=1 → a.val∈asFor313.map RootData.p := by decide +kernel
theorem lookup313 {a : ℕ} (less : a<313) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor313,A.p=a := List.mem_map.mp (allA313 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
