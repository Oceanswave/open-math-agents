import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket161792w1024:List RootData:=[⟨161873,44431937692111⟩,⟨161881,3946382136267175⟩,⟨161921,130490900657266⟩,⟨161969,4179746891681485⟩,⟨161977,2076231569310181⟩,⟨162017,3037312323779382⟩,⟨162209,1105402749181290⟩,⟨162257,1243562975238651⟩,⟨162289,1572268758334326⟩,⟨162457,4212572169164314⟩,⟨162473,3009933329340942⟩,⟨162529,1926458413958663⟩,⟨162553,2820626563778343⟩,⟨162577,3316086467828794⟩,⟨162593,880781994118487⟩,⟨162601,3965137440176649⟩,⟨162641,2176428529206609⟩,⟨162649,3117594889793018⟩,⟨162713,1810774675828808⟩]
private def fs:Array ℕ:=#[3,37,43,3,5,7,3,29,17,3,0,0,3,23,5,3,0,113,3,5,11,3,0,0,3,13,7,3,0,5,3,11,347,3,5,41,3,19,13,3,7,223,3,281,5,3,31,7,3,5,241,3,0,11,3,53,19,3,0,5,3,7,0,3,5,29,3,271,7,3,179,229,3,71,5,3,17,13,3,5,127,3,7,0,3,0,11,3,43,5,3,331,0,3,5,0,3,11,0,3,0,0,3,7,5,3,0,0,3,5,7,3,37,19,3,0,13,3,109,5,3,47,139,3,5,173,3,17]
private theorem table : ∀ i:Fin 128,let z:=8*(20224+i.val)+1;let w:=fs[i.val]!;z∈bucket161792w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose161792w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:161792≤z) (hi:z<162816) : ∃ A∈bucket161792w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20224,by omega⟩
  have eq : 8*(20224+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
