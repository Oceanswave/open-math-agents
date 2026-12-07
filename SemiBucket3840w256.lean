import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket3840w256:List RootData:=[⟨3881,8277840815⟩,⟨3889,40397698595⟩,⟨3929,13017077890⟩,⟨4001,59951993338⟩,⟨4049,58112628044⟩,⟨4057,58377519609⟩,⟨4073,42937746361⟩]
private def fs:Array ℕ:=#[23,3,7,5,3,0,0,3,5,7,3,0,31,3,59,17,3,41,5,3,0,19,3,5,37,3,0,0,3,0,7,3]
private theorem table : ∀ i:Fin 32,let z:=8*(480+i.val)+1;let w:=fs[i.val]!;z∈bucket3840w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose3840w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:3840≤z) (hi:z<4096) : ∃ A∈bucket3840w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-480,by omega⟩
  have eq : 8*(480+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
