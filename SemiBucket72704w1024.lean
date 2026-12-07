import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket72704w1024:List RootData:=[⟨72817,10946306863738⟩,⟨72889,193921153950882⟩,⟨72937,316359971338504⟩,⟨72953,275153829633706⟩,⟨72977,306270383082971⟩,⟨73009,87691627880635⟩,⟨73121,347373640566928⟩,⟨73361,257728348011722⟩,⟨73369,226728690611172⟩,⟨73417,108382342313038⟩,⟨73433,1787867643211⟩,⟨73529,261069359425983⟩,⟨73553,343681249260578⟩,⟨73561,40486820915722⟩,⟨73609,231690767221090⟩,⟨73673,215607829268512⟩,⟨73681,232228881395931⟩,⟨73721,299302522697300⟩]
private def fs:Array ℕ:=#[3,19,11,3,7,5,3,13,53,3,5,7,3,11,0,3,173,23,3,41,5,3,31,0,3,5,17,3,233,0,3,0,7,3,0,5,3,37,0,3,5,199,3,17,43,3,7,107,3,67,5,3,0,7,3,5,191,3,19,13,3,53,71,3,211,5,3,7,11,3,5,47,3,83,7,3,167,17,3,11,5,3,0,0,3,5,23,3,7,0,3,0,271,3,17,5,3,197,13,3,5,11,3,0,151,3,0,0,3,7,5,3,11,0,3,5,7,3,47,73,3,0,0,3,13,5,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(9088+i.val)+1;let w:=fs[i.val]!;z∈bucket72704w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose72704w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:72704≤z) (hi:z<73728) : ∃ A∈bucket72704w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9088,by omega⟩
  have eq : 8*(9088+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
