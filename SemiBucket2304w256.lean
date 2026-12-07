import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket2304w256:List RootData:=[⟨2377,8977041799⟩,⟨2393,10226552446⟩,⟨2417,11400857277⟩,⟨2441,6912542287⟩,⟨2473,6855367183⟩,⟨2521,12545141535⟩]
private def fs:Array ℕ:=#[5,3,11,17,3,5,13,3,23,0,3,0,7,3,0,5,3,0,31,3,5,0,3,19,11,3,7,0,3,43,5,3]
private theorem table : ∀ i:Fin 32,let z:=8*(288+i.val)+1;let w:=fs[i.val]!;z∈bucket2304w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose2304w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:2304≤z) (hi:z<2560) : ∃ A∈bucket2304w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-288,by omega⟩
  have eq : 8*(288+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
