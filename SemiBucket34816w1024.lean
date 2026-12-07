import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket34816w1024:List RootData:=[⟨34841,9018266900879⟩,⟨34849,21520061965060⟩,⟨34897,546329111456⟩,⟨34913,32708464976⟩,⟨34961,15613212826519⟩,⟨35081,4581455384715⟩,⟨35089,10114196440018⟩,⟨35129,19140613947905⟩,⟨35153,25973227036019⟩,⟨35201,1498930741901⟩,⟨35257,38722384677934⟩,⟨35281,25185001863726⟩,⟨35353,32292148950722⟩,⟨35393,20131756994019⟩,⟨35401,20729538482792⟩,⟨35449,33260530485565⟩,⟨35521,21365829927465⟩,⟨35537,12718554730751⟩,⟨35569,19477653079847⟩,⟨35593,39683892212810⟩,⟨35617,44619333144104⟩,⟨35729,30925353052154⟩,⟨35753,40751687785092⟩,⟨35801,114656475683⟩,⟨35809,10007568658746⟩]
private def fs:Array ℕ:=#[37,5,3,0,0,3,5,43,3,139,0,3,0,47,3,7,5,3,0,11,3,5,7,3,13,19,3,53,67,3,11,5,3,0,0,3,5,13,3,0,41,3,0,7,3,29,5,3,0,137,3,5,11,3,101,0,3,7,0,3,47,5,3,11,7,3,5,0,3,113,17,3,0,0,3,107,5,3,7,0,3,5,19,3,23,7,3,17,0,3,0,5,3,43,0,3,5,0,3,7,0,3,13,29,3,181,5,3,31,89,3,5,71,3,0,13,3,0,11,3,7,5,3,0,0,3,5,7]
private theorem table : ∀ i:Fin 128,let z:=8*(4352+i.val)+1;let w:=fs[i.val]!;z∈bucket34816w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose34816w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:34816≤z) (hi:z<35840) : ∃ A∈bucket34816w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4352,by omega⟩
  have eq : 8*(4352+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
