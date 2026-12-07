import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket24576w1024:List RootData:=[⟨24593,9673471822627⟩,⟨24697,7119337862122⟩,⟨24793,10148474293887⟩,⟨24809,5587068467107⟩,⟨24841,1642478898594⟩,⟨24889,10806318494401⟩,⟨24953,15352436167590⟩,⟨24977,8130588559165⟩,⟨25033,14892203029888⟩,⟨25057,989595990404⟩,⟨25073,5160292807522⟩,⟨25097,9142934764346⟩,⟨25121,7660267630023⟩,⟨25153,5666175911071⟩,⟨25169,1864173770100⟩,⟨25321,3554427164799⟩,⟨25409,153927213011⟩,⟨25457,15485645160996⟩,⟨25537,4847228229648⟩,⟨25561,4189555858768⟩,⟨25577,4338506153153⟩]
private def fs:Array ℕ:=#[7,3,0,73,3,103,5,3,41,157,3,5,11,3,7,0,3,13,59,3,29,5,3,11,17,3,5,0,3,0,13,3,19,0,3,7,5,3,139,0,3,5,7,3,97,11,3,0,109,3,0,5,3,23,89,3,5,0,3,37,0,3,0,7,3,0,5,3,0,13,3,5,0,3,0,17,3,7,11,3,151,5,3,43,7,3,5,127,3,11,41,3,17,0,3,13,5,3,7,23,3,5,67,3,0,7,3,29,13,3,0,5,3,83,71,3,5,31,3,7,0,3,11,0,3,0,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(3072+i.val)+1;let w:=fs[i.val]!;z∈bucket24576w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose24576w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:24576≤z) (hi:z<25600) : ∃ A∈bucket24576w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3072,by omega⟩
  have eq : 8*(3072+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
