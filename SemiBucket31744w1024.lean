import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket31744w1024:List RootData:=[⟨31769,7254119982546⟩,⟨31793,27757622962845⟩,⟨31817,31795629011490⟩,⟨31849,31409062940989⟩,⟨31873,346653072154⟩,⟨32009,14728424481247⟩,⟨32057,22905066232233⟩,⟨32089,27389505435453⟩,⟨32233,24572872719915⟩,⟨32257,28340407339078⟩,⟨32297,30452322758731⟩,⟨32321,45924160930⟩,⟨32353,10545394763197⟩,⟨32369,12118567672872⟩,⟨32377,19594786669558⟩,⟨32401,11712644256979⟩,⟨32441,31715263978038⟩,⟨32497,24592025851866⟩,⟨32537,29425307015225⟩,⟨32561,11732388378432⟩,⟨32569,24663977229285⟩,⟨32609,14993638684666⟩,⟨32633,12137316155230⟩,⟨32713,34317364726961⟩]
private def fs:Array ℕ:=#[5,113,3,0,43,3,0,7,3,0,5,3,17,0,3,5,0,3,11,167,3,7,137,3,109,5,3,31,7,3,5,13,3,0,101,3,103,179,3,0,5,3,7,0,3,5,17,3,19,7,3,11,29,3,23,5,3,13,31,3,5,0,3,7,0,3,59,19,3,0,5,3,0,11,3,5,0,3,0,0,3,29,0,3,7,5,3,0,37,3,5,7,3,53,0,3,13,17,3,0,5,3,0,0,3,5,11,3,0,13,3,0,7,3,17,5,3,11,97,3,5,0,3,23,19,3,7,181]
private theorem table : ∀ i:Fin 128,let z:=8*(3968+i.val)+1;let w:=fs[i.val]!;z∈bucket31744w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose31744w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:31744≤z) (hi:z<32768) : ∃ A∈bucket31744w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3968,by omega⟩
  have eq : 8*(3968+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
