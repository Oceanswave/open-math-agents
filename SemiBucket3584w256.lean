import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket3584w256:List RootData:=[⟨3593,36682792427⟩,⟨3617,11090473660⟩,⟨3673,30150017832⟩,⟨3697,20608500730⟩,⟨3761,24386488325⟩,⟨3769,15672493656⟩,⟨3793,26582562469⟩,⟨3833,29303591659⟩]
private def fs:Array ℕ:=#[3,0,13,3,0,5,3,11,41,3,5,0,3,7,0,3,47,61,3,37,5,3,0,0,3,5,0,3,13,11,3,0]
private theorem table : ∀ i:Fin 32,let z:=8*(448+i.val)+1;let w:=fs[i.val]!;z∈bucket3584w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose3584w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:3584≤z) (hi:z<3840) : ∃ A∈bucket3584w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-448,by omega⟩
  have eq : 8*(448+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
