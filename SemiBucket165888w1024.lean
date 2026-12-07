import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket165888w1024:List RootData:=[⟨165961,3748882068078248⟩,⟨166081,3415923502813371⟩,⟨166169,1683474873448808⟩,⟨166273,4570375900933617⟩,⟨166289,4090007900533015⟩,⟨166297,2965911534081283⟩,⟨166393,4447335420594684⟩,⟨166409,1073263322583938⟩,⟨166417,2714662755958968⟩,⟨166457,3017653753103110⟩,⟨166561,224851031083734⟩,⟨166601,1554536622027100⟩,⟨166609,954351443143240⟩,⟨166657,47571198554030⟩,⟨166841,3122481722236581⟩,⟨166849,2295515563971487⟩]
private def fs:Array ℕ:=#[19,3,5,11,3,73,17,3,263,0,3,7,5,3,11,41,3,5,7,3,13,211,3,17,0,3,163,5,3,283,23,3,5,13,3,0,11,3,19,7,3,359,5,3,37,83,3,5,0,3,0,0,3,7,59,3,41,5,3,13,7,3,5,0,3,0,0,3,149,11,3,0,5,3,7,29,3,5,73,3,11,7,3,151,0,3,157,5,3,0,0,3,5,281,3,7,0,3,13,23,3,89,5,3,29,137,3,5,17,3,79,13,3,11,19,3,7,5,3,0,0,3,5,7,3,17,47,3]
private theorem table : ∀ i:Fin 128,let z:=8*(20736+i.val)+1;let w:=fs[i.val]!;z∈bucket165888w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose165888w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:165888≤z) (hi:z<166912) : ∃ A∈bucket165888w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20736,by omega⟩
  have eq : 8*(20736+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
