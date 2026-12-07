import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor281 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩]
def middle281 : RootData := ⟨281,1340430⟩
private theorem allA281 : ∀ a : Fin 281, a.val.Prime → a.val%8=1 → a.val∈asFor281.map RootData.p := by decide +kernel
theorem lookup281 {a : ℕ} (less : a<281) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor281,A.p=a := List.mem_map.mp (allA281 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
