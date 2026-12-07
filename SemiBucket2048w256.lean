import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket2048w256:List RootData:=[⟨2081,4400142450⟩,⟨2089,4895259667⟩,⟨2113,5373482832⟩,⟨2129,8775063953⟩,⟨2137,5948775183⟩,⟨2153,6059999827⟩,⟨2161,381074727⟩,⟨2273,7627505635⟩,⟨2281,8431783856⟩,⟨2297,6947844832⟩]
private def fs:Array ℕ:=#[3,11,5,3,0,0,3,5,0,3,0,0,3,0,0,3,7,5,3,31,47,3,5,7,3,13,37,3,0,0,3,0]
private theorem table : ∀ i:Fin 32,let z:=8*(256+i.val)+1;let w:=fs[i.val]!;z∈bucket2048w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose2048w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:2048≤z) (hi:z<2304) : ∃ A∈bucket2048w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-256,by omega⟩
  have eq : 8*(256+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
