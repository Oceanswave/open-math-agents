import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket29696w1024:List RootData:=[⟨29753,16510745409662⟩,⟨29761,21020415533835⟩,⟨29833,15738957003047⟩,⟨29873,14607308401371⟩,⟨29881,14273093229577⟩,⟨29921,11202944198539⟩,⟨30089,18476407905488⟩,⟨30097,10664032433008⟩,⟨30113,25759799974917⟩,⟨30137,24564807098821⟩,⟨30161,18869703175941⟩,⟨30169,22718264477453⟩,⟨30241,22776219741450⟩,⟨30313,10755873830723⟩,⟨30449,26827514118689⟩,⟨30497,22314069693859⟩,⟨30529,12674556608416⟩,⟨30553,4492213971460⟩,⟨30577,3163835174609⟩,⟨30593,23245484788788⟩,⟨30649,16216892570866⟩,⟨30689,9159071286077⟩,⟨30697,14025008345003⟩,⟨30713,10994717764523⟩]
private def fs:Array ℕ:=#[3,5,43,3,7,131,3,0,0,3,11,5,3,17,13,3,5,0,3,19,73,3,0,0,3,7,5,3,0,173,3,5,7,3,23,31,3,89,19,3,13,5,3,11,151,3,5,17,3,0,0,3,0,7,3,0,5,3,0,0,3,5,109,3,17,11,3,7,0,3,79,5,3,107,7,3,5,0,3,13,23,3,127,97,3,37,5,3,7,47,3,5,13,3,0,7,3,31,11,3,0,5,3,23,0,3,5,0,3,7,0,3,0,71,3,17,5,3,13,0,3,5,37,3,0,0,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(3712+i.val)+1;let w:=fs[i.val]!;z∈bucket29696w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose29696w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:29696≤z) (hi:z<30720) : ∃ A∈bucket29696w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3712,by omega⟩
  have eq : 8*(3712+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
