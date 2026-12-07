import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket47104w1024:List RootData:=[⟨47129,82923922771453⟩,⟨47137,65492850876712⟩,⟨47161,53986021857533⟩,⟨47297,25227633005639⟩,⟨47353,102216453057055⟩,⟨47417,48977367877577⟩,⟨47441,2434603726945⟩,⟨47497,58975925352381⟩,⟨47513,2777158073947⟩,⟨47521,17261362266769⟩,⟨47569,55731241285737⟩,⟨47609,45071376698459⟩,⟨47657,80131232273004⟩,⟨47681,12625889592150⟩,⟨47713,31455503584440⟩,⟨47737,51772104655834⟩,⟨47777,73836551314262⟩,⟨47809,27469863119840⟩,⟨47857,57106845256020⟩,⟨47881,87611263193781⟩,⟨47969,102505582576510⟩,⟨47977,19689260776028⟩,⟨48017,71012439686179⟩,⟨48049,87991626903587⟩,⟨48073,30870076163818⟩,⟨48121,43983421939811⟩]
private def fs:Array ℕ:=#[5,11,3,0,0,3,61,0,3,13,5,3,7,17,3,5,149,3,37,7,3,41,13,3,0,5,3,79,19,3,5,0,3,7,11,3,83,107,3,0,5,3,0,23,3,5,29,3,13,0,3,0,0,3,7,5,3,199,0,3,5,7,3,0,17,3,19,11,3,0,5,3,0,103,3,5,0,3,11,0,3,17,7,3,0,5,3,13,0,3,5,31,3,59,0,3,7,0,3,211,5,3,173,7,3,5,79,3,0,0,3,11,23,3,0,5,3,7,0,3,5,0,3,19,7,3,13,0]
private theorem table : ∀ i:Fin 128,let z:=8*(5888+i.val)+1;let w:=fs[i.val]!;z∈bucket47104w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose47104w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:47104≤z) (hi:z<48128) : ∃ A∈bucket47104w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5888,by omega⟩
  have eq : 8*(5888+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
