import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket81920w1024:List RootData:=[⟨81929,318188370283342⟩,⟨81937,16956973050246⟩,⟨81953,391517992796495⟩,⟨82009,399297416946865⟩,⟨82073,260976042319976⟩,⟨82129,64796832281717⟩,⟨82153,189407079787103⟩,⟨82193,447430829521811⟩,⟨82217,68228256368728⟩,⟨82241,118098020921710⟩,⟨82361,524836699772290⟩,⟨82393,531819830446454⟩,⟨82457,290834632127770⟩,⟨82529,558892407574836⟩,⟨82561,411424460878936⟩,⟨82601,103175000779512⟩,⟨82609,115199679746507⟩,⟨82633,435094511356508⟩,⟨82657,494696741781355⟩,⟨82721,268298886021626⟩,⟨82729,366359359829650⟩,⟨82793,464490342325144⟩,⟨82889,372952502454401⟩,⟨82913,46759657535552⟩]
private def fs:Array ℕ:=#[3,0,0,3,0,11,3,7,5,3,43,0,3,5,7,3,11,31,3,0,79,3,53,5,3,13,0,3,5,0,3,127,37,3,0,7,3,0,5,3,0,233,3,5,29,3,19,17,3,7,191,3,137,5,3,0,7,3,5,0,3,23,73,3,13,19,3,0,5,3,7,11,3,5,109,3,0,7,3,31,0,3,11,5,3,0,0,3,5,0,3,7,0,3,47,89,3,41,5,3,0,0,3,5,11,3,37,23,3,0,31,3,7,5,3,11,13,3,5,7,3,0,19,3,0,101,3,197]
private theorem table : ∀ i:Fin 128,let z:=8*(10240+i.val)+1;let w:=fs[i.val]!;z∈bucket81920w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose81920w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:81920≤z) (hi:z<82944) : ∃ A∈bucket81920w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10240,by omega⟩
  have eq : 8*(10240+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
