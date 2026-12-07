import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket70656w1024:List RootData:=[⟨70657,334076170606876⟩,⟨70729,19335206069595⟩,⟨70753,189634508166926⟩,⟨70769,71124494184105⟩,⟨70793,324155288241605⟩,⟨70841,74051736402682⟩,⟨70849,231325301332382⟩,⟨70913,295234673752346⟩,⟨70921,79225493924177⟩,⟨70937,39244866367628⟩,⟨70969,116134330301219⟩,⟨71081,242593663925802⟩,⟨71089,64387243851388⟩,⟨71129,343586354640480⟩,⟨71153,188095553607785⟩,⟨71161,312032569325544⟩,⟨71209,95352639859106⟩,⟨71233,182292625413040⟩,⟨71249,92677872033132⟩,⟨71257,287532837186173⟩,⟨71329,334303637235519⟩,⟨71353,247099831798612⟩,⟨71473,182737414952238⟩,⟨71537,280795011589878⟩,⟨71569,180773971988483⟩,⟨71593,120940611969415⟩,⟨71633,218724220402326⟩]
private def fs:Array ℕ:=#[0,3,29,13,3,11,5,3,7,0,3,5,0,3,0,7,3,0,101,3,23,5,3,0,0,3,5,11,3,7,31,3,0,0,3,0,5,3,11,0,3,5,13,3,17,47,3,251,19,3,7,5,3,0,0,3,5,7,3,0,11,3,0,0,3,109,5,3,13,0,3,5,0,3,0,0,3,263,7,3,83,5,3,73,0,3,5,0,3,23,137,3,7,11,3,17,5,3,199,7,3,5,0,3,11,19,3,13,37,3,0,5,3,7,0,3,5,0,3,101,7,3,0,31,3,131,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(8832+i.val)+1;let w:=fs[i.val]!;z∈bucket70656w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose70656w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:70656≤z) (hi:z<71680) : ∃ A∈bucket70656w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8832,by omega⟩
  have eq : 8*(8832+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
