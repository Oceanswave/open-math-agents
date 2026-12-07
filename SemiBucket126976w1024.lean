import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket126976w1024:List RootData:=[⟨127033,907230904650034⟩,⟨127081,830754581074984⟩,⟨127217,565345640631073⟩,⟨127241,1819914322779799⟩,⟨127249,942719361090644⟩,⟨127289,441092552904597⟩,⟨127297,1295360881059076⟩,⟨127321,1192799643527068⟩,⟨127481,1026021040755048⟩,⟨127529,1648943156127292⟩,⟨127601,691626859034558⟩,⟨127609,215169306881086⟩,⟨127649,161399619087762⟩,⟨127657,761743302409439⟩,⟨127681,1931716659621130⟩,⟨127817,902399702678886⟩,⟨127849,1493974672558633⟩,⟨127873,25307870704037⟩,⟨127913,1375897323947817⟩,⟨127921,1778985984154323⟩]
private def fs:Array ℕ:=#[19,5,3,7,107,3,5,0,3,13,7,3,83,0,3,149,5,3,23,19,3,5,13,3,7,17,3,11,131,3,0,5,3,0,0,3,5,137,3,0,0,3,17,0,3,7,5,3,13,11,3,5,7,3,43,47,3,19,31,3,11,5,3,0,23,3,5,29,3,0,89,3,229,7,3,113,5,3,0,0,3,5,11,3,0,0,3,7,0,3,277,5,3,11,7,3,5,43,3,67,13,3,47,227,3,0,5,3,7,0,3,5,0,3,19,7,3,0,0,3,31,5,3,41,73,3,5,17]
private theorem table : ∀ i:Fin 128,let z:=8*(15872+i.val)+1;let w:=fs[i.val]!;z∈bucket126976w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose126976w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:126976≤z) (hi:z<128000) : ∃ A∈bucket126976w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15872,by omega⟩
  have eq : 8*(15872+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
