import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket2560w256:List RootData:=[⟨2593,10593375407⟩,⟨2609,3800158763⟩,⟨2617,3771621008⟩,⟨2633,11849315345⟩,⟨2657,13441307987⟩,⟨2689,5111284121⟩,⟨2713,2601240738⟩,⟨2729,6062373478⟩,⟨2753,14878787002⟩,⟨2777,4479009191⟩,⟨2801,6457882539⟩]
private def fs:Array ℕ:=#[13,7,3,5,0,3,0,0,3,0,19,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,0,53]
private theorem table : ∀ i:Fin 32,let z:=8*(320+i.val)+1;let w:=fs[i.val]!;z∈bucket2560w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose2560w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:2560≤z) (hi:z<2816) : ∃ A∈bucket2560w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-320,by omega⟩
  have eq : 8*(320+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
