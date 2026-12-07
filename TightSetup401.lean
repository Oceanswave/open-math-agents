import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor401 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩, ⟨337,35979553⟩, ⟨353,12280447⟩]
def middle401 : RootData := ⟨401,37850836⟩
private theorem allA401 : ∀ a : Fin 401, a.val.Prime → a.val%8=1 → a.val∈asFor401.map RootData.p := by decide +kernel
theorem lookup401 {a : ℕ} (less : a<401) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor401,A.p=a := List.mem_map.mp (allA401 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
