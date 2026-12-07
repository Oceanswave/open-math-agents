import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor353 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩, ⟨337,35979553⟩]
def middle353 : RootData := ⟨353,12280447⟩
private theorem allA353 : ∀ a : Fin 353, a.val.Prime → a.val%8=1 → a.val∈asFor353.map RootData.p := by decide +kernel
theorem lookup353 {a : ℕ} (less : a<353) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor353,A.p=a := List.mem_map.mp (allA353 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
