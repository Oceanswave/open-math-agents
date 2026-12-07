import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket3328w256:List RootData:=[⟨3329,1208188061⟩,⟨3361,6958106859⟩,⟨3433,28485576789⟩,⟨3449,34400426974⟩,⟨3457,14240200568⟩,⟨3529,28552589788⟩]
private def fs:Array ℕ:=#[0,47,3,7,0,3,11,5,3,19,7,3,5,0,3,0,0,3,23,59,3,13,5,3,7,0,3,5,11,3,43,7]
private theorem table : ∀ i:Fin 32,let z:=8*(416+i.val)+1;let w:=fs[i.val]!;z∈bucket3328w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose3328w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:3328≤z) (hi:z<3584) : ∃ A∈bucket3328w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-416,by omega⟩
  have eq : 8*(416+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
