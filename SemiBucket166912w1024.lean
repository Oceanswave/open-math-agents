import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket166912w1024:List RootData:=[⟨167009,2331281479622532⟩,⟨167017,2094910892373451⟩,⟨167033,284836899265159⟩,⟨167081,1714586432715625⟩,⟨167113,68346626359034⟩,⟨167177,1492741095999133⟩,⟨167249,328361820926698⟩,⟨167329,1498128035230192⟩,⟨167393,27314172842715⟩,⟨167441,3305840808257127⟩,⟨167449,3251875452268151⟩,⟨167521,2163886680458578⟩,⟨167537,864878184096550⟩,⟨167593,4667582434767745⟩,⟨167633,2317662104825354⟩,⟨167641,3960664184164532⟩,⟨167729,3691585698934292⟩,⟨167777,1154673971441420⟩,⟨167801,3142783960734069⟩,⟨167809,1291571243362544⟩,⟨167873,2035545442628366⟩]
private def fs:Array ℕ:=#[83,71,3,97,5,3,199,11,3,5,41,3,0,0,3,0,7,3,11,5,3,0,13,3,5,0,3,37,397,3,7,17,3,0,5,3,61,7,3,5,11,3,0,19,3,47,409,3,13,5,3,7,0,3,5,113,3,31,7,3,0,13,3,23,5,3,0,0,3,5,223,3,7,11,3,127,0,3,0,5,3,19,17,3,5,0,3,13,31,3,0,0,3,7,5,3,73,61,3,5,7,3,0,59,3,227,11,3,0,5,3,0,0,3,5,157,3,11,229,3,0,7,3,379,5,3,13,307]
private theorem table : ∀ i:Fin 128,let z:=8*(20864+i.val)+1;let w:=fs[i.val]!;z∈bucket166912w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose166912w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:166912≤z) (hi:z<167936) : ∃ A∈bucket166912w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20864,by omega⟩
  have eq : 8*(20864+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
