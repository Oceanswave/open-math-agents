import MinimumMultiplierDirections
namespace PowerfulEuclid.EqualityCase.MinimumMultiplier
open PowerfulEuclid.Three
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
private theorem pr35281:Nat.Prime 35281:=fromLucas 35281 23 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨5,by decide⟩, ⟨7,by decide⟩, ⟨7,by decide⟩] (by decide +kernel)
private theorem pr1249:Nat.Prime 1249:=fromLucas 1249 7 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨13,by decide⟩] (by decide +kernel)
private theorem pr1738609:Nat.Prime 1738609:=fromLucas 1738609 13 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨29,by decide⟩, ⟨1249,pr1249⟩] (by decide +kernel)
private theorem pr1609:Nat.Prime 1609:=fromLucas 1609 7 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨67,by decide⟩] (by decide +kernel)
private theorem pr2394193:Nat.Prime 2394193:=fromLucas 2394193 5 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨31,by decide⟩, ⟨1609,pr1609⟩] (by decide +kernel)
private theorem pr172381897:Nat.Prime 172381897:=fromLucas 172381897 10 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨2394193,pr2394193⟩] (by decide +kernel)
private theorem pr3089:Nat.Prime 3089:=fromLucas 3089 3 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨193,by decide⟩] (by decide +kernel)
private theorem pr79479971:Nat.Prime 79479971:=fromLucas 79479971 2 [⟨2,by decide⟩, ⟨5,by decide⟩, ⟨31,by decide⟩, ⟨83,by decide⟩, ⟨3089,pr3089⟩] (by decide +kernel)
private theorem pr81220264445017:Nat.Prime 81220264445017:=fromLucas 81220264445017 7 [⟨2,by decide⟩, ⟨2,by decide⟩, ⟨2,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨3,by decide⟩, ⟨19,by decide⟩, ⟨83,by decide⟩, ⟨79479971,pr79479971⟩] (by decide +kernel)
theorem next_attained:nextX.Coprime nextY ∧ 0<nextX ∧ 0<nextY ∧ 1<nextT ∧
    nextX^4+nextY^4=minimum*nextT ∧ minimum.Coprime nextT:=by decide +kernel
theorem next_squarefree:Squarefree nextT:=by
  change Squarefree (35281*(1738609*(172381897*81220264445017)):ℕ)
  exact (Nat.squarefree_mul (by decide +kernel)).mpr ⟨pr35281.squarefree,(Nat.squarefree_mul (by decide +kernel)).mpr
    ⟨pr1738609.squarefree,(Nat.squarefree_mul (by decide +kernel)).mpr ⟨pr172381897.squarefree,pr81220264445017.squarefree⟩⟩⟩
#print axioms next_attained
#print axioms next_squarefree
end PowerfulEuclid.EqualityCase.MinimumMultiplier
