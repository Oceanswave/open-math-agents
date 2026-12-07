import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket144384w1024:List RootData:=[⟨144409,1476174775821779⟩,⟨144481,294701775980578⟩,⟨144497,648502930227137⟩,⟨144569,1767899404686516⟩,⟨144577,891046053556268⟩,⟨144593,958236700172524⟩,⟨144737,1582266089682149⟩,⟨144817,2411947085132605⟩,⟨144889,754903594664460⟩,⟨144961,1407155576790522⟩,⟨145009,1258208730535056⟩,⟨145121,2597437869039135⟩,⟨145177,67090190822281⟩,⟨145193,295024877399006⟩,⟨145289,723348915087766⟩,⟨145361,2858972559242932⟩]
private def fs:Array ℕ:=#[5,3,197,0,3,5,97,3,17,19,3,7,0,3,0,5,3,13,7,3,5,31,3,0,0,3,0,23,3,11,5,3,7,79,3,5,199,3,41,7,3,47,17,3,0,5,3,19,71,3,5,11,3,7,0,3,13,241,3,17,5,3,11,0,3,5,19,3,37,13,3,43,0,3,7,5,3,83,0,3,5,7,3,31,11,3,239,59,3,373,5,3,0,17,3,5,23,3,179,0,3,0,7,3,19,5,3,61,13,3,5,53,3,0,31,3,7,11,3,23,5,3,0,7,3,5,347,3]
private theorem table : ∀ i:Fin 128,let z:=8*(18048+i.val)+1;let w:=fs[i.val]!;z∈bucket144384w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose144384w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:144384≤z) (hi:z<145408) : ∃ A∈bucket144384w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18048,by omega⟩
  have eq : 8*(18048+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
