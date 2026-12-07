import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket59392w1024:List RootData:=[⟨59393,22479879751309⟩,⟨59417,88537924977908⟩,⟨59441,72704883768396⟩,⟨59473,162757729216591⟩,⟨59497,86885403501975⟩,⟨59513,202245213545752⟩,⟨59561,202026452532438⟩,⟨59617,150358243681891⟩,⟨59729,147164157330738⟩,⟨59753,202697715070186⟩,⟨59809,38025833231516⟩,⟨59833,135981989464638⟩,⟨59921,111589728030538⟩,⟨59929,23104922443984⟩,⟨60017,171725495068803⟩,⟨60041,8560288749602⟩,⟨60089,199378832033078⟩,⟨60161,129925309522693⟩,⟨60169,100263558517378⟩,⟨60209,73201963121932⟩,⟨60217,30406862647477⟩,⟨60257,216581057774914⟩,⟨60289,211843211572070⟩,⟨60337,210410806228208⟩,⟨60353,207369725110952⟩]
private def fs:Array ℕ:=#[0,191,3,0,5,3,0,13,3,5,0,3,19,0,3,0,7,3,29,5,3,0,71,3,5,23,3,11,0,3,7,19,3,13,5,3,37,7,3,5,211,3,0,31,3,0,13,3,23,5,3,7,0,3,5,0,3,97,7,3,11,233,3,89,5,3,0,0,3,5,167,3,7,37,3,17,29,3,0,5,3,0,11,3,5,13,3,0,19,3,47,59,3,7,5,3,0,0,3,5,7,3,0,0,3,29,107,3,0,5,3,13,0,3,5,11,3,23,0,3,0,7,3,173,5,3,11,193]
private theorem table : ∀ i:Fin 128,let z:=8*(7424+i.val)+1;let w:=fs[i.val]!;z∈bucket59392w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose59392w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:59392≤z) (hi:z<60416) : ∃ A∈bucket59392w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7424,by omega⟩
  have eq : 8*(7424+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
