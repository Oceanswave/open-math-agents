import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket45056w1024:List RootData:=[⟨45121,33943017015400⟩,⟨45137,67099230809299⟩,⟨45161,38104977650969⟩,⟨45233,42218565360077⟩,⟨45281,2837809385792⟩,⟨45289,33802318142572⟩,⟨45329,75124241317562⟩,⟨45337,48530761526604⟩,⟨45361,85237207118773⟩,⟨45377,32822331126906⟩,⟨45433,36429104028965⟩,⟨45481,67327556177371⟩,⟨45497,85628806047156⟩,⟨45553,1095180208101⟩,⟨45569,69328039445299⟩,⟨45641,83685796728230⟩,⟨45673,71584038845457⟩,⟨45697,5193615372810⟩,⟨45737,82764231503547⟩,⟨45817,84533944912650⟩,⟨45833,2441998028127⟩,⟨45841,39273477410866⟩,⟨45953,53843192672756⟩,⟨46049,6297284475257⟩,⟨46073,80664407891691⟩]
private def fs:Array ℕ:=#[3,5,7,3,11,13,3,197,0,3,0,5,3,0,17,3,5,43,3,53,103,3,0,7,3,167,5,3,0,0,3,5,113,3,0,0,3,7,0,3,0,5,3,83,7,3,5,0,3,47,131,3,37,0,3,0,5,3,7,11,3,5,0,3,0,7,3,127,31,3,11,5,3,0,191,3,5,0,3,7,0,3,17,13,3,0,5,3,67,37,3,5,11,3,19,0,3,0,0,3,7,5,3,11,109,3,5,7,3,13,71,3,0,19,3,23,5,3,157,139,3,5,13,3,0,11,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(5632+i.val)+1;let w:=fs[i.val]!;z∈bucket45056w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose45056w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:45056≤z) (hi:z<46080) : ∃ A∈bucket45056w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5632,by omega⟩
  have eq : 8*(5632+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
