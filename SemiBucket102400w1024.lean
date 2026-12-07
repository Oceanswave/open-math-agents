import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket102400w1024:List RootData:=[⟨102409,995521174301593⟩,⟨102433,433671965798421⟩,⟨102481,169770346134780⟩,⟨102497,1051766506411186⟩,⟨102593,472464157241629⟩,⟨102673,103439877179489⟩,⟨102761,730674447659903⟩,⟨102769,1028698109931830⟩,⟨102793,615671138694207⟩,⟨102841,545548791957425⟩,⟨102881,1001310389883777⟩,⟨102913,496401596812382⟩,⟨102929,544210791169031⟩,⟨102953,566224949060769⟩,⟨103001,748713266575863⟩,⟨103049,536132728606005⟩,⟨103177,642194390757557⟩,⟨103217,976362985923678⟩,⟨103289,447473357707841⟩,⟨103393,142573097701454⟩,⟨103409,160044064542523⟩]
private def fs:Array ℕ:=#[13,0,3,5,0,3,53,29,3,7,0,3,0,5,3,157,7,3,5,11,3,109,67,3,0,37,3,89,5,3,7,23,3,5,0,3,29,7,3,13,139,3,71,5,3,0,0,3,5,0,3,7,11,3,17,0,3,73,5,3,0,31,3,5,0,3,0,79,3,0,19,3,7,5,3,0,239,3,5,7,3,0,257,3,59,11,3,131,5,3,101,13,3,5,29,3,11,0,3,37,7,3,0,5,3,17,223,3,5,61,3,0,53,3,7,277,3,13,5,3,41,7,3,5,0,3,0,19]
private theorem table : ∀ i:Fin 128,let z:=8*(12800+i.val)+1;let w:=fs[i.val]!;z∈bucket102400w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose102400w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:102400≤z) (hi:z<103424) : ∃ A∈bucket102400w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12800,by omega⟩
  have eq : 8*(12800+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
