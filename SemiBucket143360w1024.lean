import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket143360w1024:List RootData:=[⟨143401,2660540648695325⟩,⟨143489,1565504417406630⟩,⟨143513,2606878364910749⟩,⟨143537,2463965195883056⟩,⟨143569,2361066764646234⟩,⟨143593,800519449882939⟩,⟨143609,1319038619122337⟩,⟨143617,1828341163748409⟩,⟨143729,331842784839393⟩,⟨143833,2592469380005430⟩,⟨143873,1690795212993922⟩,⟨143881,1296011965390274⟩,⟨143953,398001861445093⟩,⟨143977,2432880905063023⟩,⟨144073,1442387779804634⟩,⟨144161,1643867085400850⟩,⟨144169,2546947461043362⟩,⟨144241,1152355112438516⟩,⟨144289,1535876044535551⟩]
private def fs:Array ℕ:=#[3,307,13,3,19,0,3,173,5,3,191,37,3,5,11,3,0,17,3,0,7,3,0,5,3,11,0,3,5,0,3,0,0,3,7,379,3,97,5,3,23,7,3,5,137,3,0,11,3,29,233,3,61,5,3,7,31,3,5,0,3,19,7,3,0,0,3,13,5,3,43,163,3,5,0,3,7,0,3,311,11,3,79,5,3,17,23,3,5,0,3,11,103,3,211,167,3,7,5,3,0,0,3,5,7,3,13,29,3,23,0,3,181,5,3,223,0,3,5,13,3,101,37,3,11,7,3,353]
private theorem table : ∀ i:Fin 128,let z:=8*(17920+i.val)+1;let w:=fs[i.val]!;z∈bucket143360w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose143360w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:143360≤z) (hi:z<144384) : ∃ A∈bucket143360w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17920,by omega⟩
  have eq : 8*(17920+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
