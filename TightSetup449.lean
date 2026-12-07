import SmallPairTriples
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
def asFor449 : List RootData := [⟨17,4514⟩, ⟨41,22629⟩, ⟨73,91625⟩, ⟨89,270241⟩, ⟨97,391944⟩, ⟨113,823562⟩, ⟨137,1992655⟩, ⟨193,1048998⟩, ⟨233,1620736⟩, ⟨241,470221⟩, ⟨257,2786458⟩, ⟨281,1340430⟩, ⟨313,17624592⟩, ⟨337,35979553⟩, ⟨353,12280447⟩, ⟨401,37850836⟩, ⟨409,61375292⟩, ⟨433,37219735⟩]
def middle449 : RootData := ⟨449,64726166⟩
private theorem allA449 : ∀ a : Fin 449, a.val.Prime → a.val%8=1 → a.val∈asFor449.map RootData.p := by decide +kernel
theorem lookup449 {a : ℕ} (less : a<449) (pr : a.Prime) (md : a%8=1) : ∃ A∈asFor449,A.p=a := List.mem_map.mp (allA449 ⟨a,less⟩ pr md)
end PowerfulEuclid.PrimeFactorBound.TightTriple
