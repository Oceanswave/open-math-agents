import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket125952w1024:List RootData:=[⟨126001,1046876789011252⟩,⟨126041,474394635297339⟩,⟨126097,1120633884742711⟩,⟨126233,1756843001959038⟩,⟨126241,522313887887148⟩,⟨126257,1600301782439363⟩,⟨126337,977480005448359⟩,⟨126433,1297928363560929⟩,⟨126457,565628274825556⟩,⟨126473,911428265819598⟩,⟨126481,5323100864650⟩,⟨126601,142893466999021⟩,⟨126641,78035741181344⟩,⟨126713,642533725843288⟩,⟨126761,1000526716401590⟩,⟨126857,292014797810075⟩,⟨126913,503768627421438⟩,⟨126961,342806517645886⟩]
private def fs:Array ℕ:=#[17,3,103,263,3,7,0,3,23,5,3,0,7,3,5,139,3,17,0,3,13,29,3,11,5,3,7,281,3,5,53,3,61,7,3,0,0,3,0,5,3,37,47,3,5,11,3,7,0,3,29,17,3,43,5,3,11,83,3,5,0,3,31,0,3,0,0,3,7,5,3,19,13,3,5,7,3,23,11,3,71,0,3,53,5,3,0,41,3,5,19,3,151,31,3,0,7,3,13,5,3,0,17,3,5,103,3,173,29,3,7,11,3,0,5,3,181,7,3,5,0,3,11,23,3,79,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(15744+i.val)+1;let w:=fs[i.val]!;z∈bucket125952w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose125952w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:125952≤z) (hi:z<126976) : ∃ A∈bucket125952w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15744,by omega⟩
  have eq : 8*(15744+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
