import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket118784w1024:List RootData:=[⟨118801,475000785947428⟩,⟨118873,846588014197493⟩,⟨118897,1264178456473226⟩,⟨118913,646898688711333⟩,⟨119033,1298135570882393⟩,⟨119057,1322838522273750⟩,⟨119089,1025727349863157⟩,⟨119129,244090232596786⟩,⟨119233,866550490293675⟩,⟨119297,642439837236090⟩,⟨119321,1440861344192241⟩,⟨119417,597712564851001⟩,⟨119489,547073080483159⟩,⟨119513,1145945667708907⟩,⟨119569,349102454421216⟩,⟨119617,780795232228467⟩,⟨119633,1178091570139250⟩,⟨119657,143948111032397⟩,⟨119689,1663800999997299⟩,⟨119737,953491819765926⟩]
private def fs:Array ℕ:=#[3,211,0,3,131,5,3,23,157,3,5,0,3,61,0,3,0,11,3,7,5,3,337,271,3,5,7,3,11,17,3,0,13,3,0,5,3,193,0,3,5,311,3,0,109,3,17,7,3,37,5,3,199,23,3,5,0,3,13,31,3,7,101,3,0,5,3,0,7,3,5,13,3,79,19,3,23,139,3,0,5,3,7,11,3,5,37,3,0,7,3,0,47,3,11,5,3,13,0,3,5,59,3,7,0,3,0,181,3,0,5,3,19,0,3,5,11,3,67,0,3,31,23,3,7,5,3,11]
private theorem table : ∀ i:Fin 128,let z:=8*(14848+i.val)+1;let w:=fs[i.val]!;z∈bucket118784w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose118784w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:118784≤z) (hi:z<119808) : ∃ A∈bucket118784w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14848,by omega⟩
  have eq : 8*(14848+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
