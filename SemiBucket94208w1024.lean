import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket94208w1024:List RootData:=[⟨94273,127283562980894⟩,⟨94321,724534180553648⟩,⟨94433,596189640467344⟩,⟨94441,743428206414566⟩,⟨94513,655346099663778⟩,⟨94529,797190038055352⟩,⟨94561,833128231485450⟩,⟨94649,812486471462389⟩,⟨94777,734956222909760⟩,⟨94793,646821604659624⟩,⟨94841,609903103978649⟩,⟨94849,80918407004590⟩,⟨94873,469782696671593⟩,⟨94889,327886251222491⟩,⟨94961,742299587590513⟩,⟨94993,249053257354005⟩,⟨95009,575452131970068⟩,⟨95089,226768723364518⟩,⟨95153,115043585469223⟩,⟨95177,420791000460570⟩]
private def fs:Array ℕ:=#[3,71,5,3,7,307,3,5,0,3,13,7,3,37,0,3,29,5,3,127,11,3,5,13,3,7,263,3,0,0,3,11,5,3,107,61,3,5,0,3,0,17,3,23,0,3,7,5,3,13,37,3,5,7,3,0,103,3,17,73,3,281,5,3,11,43,3,5,19,3,97,0,3,0,7,3,53,5,3,0,0,3,5,0,3,0,11,3,7,23,3,139,5,3,0,7,3,5,0,3,0,13,3,29,101,3,19,5,3,7,0,3,5,227,3,251,7,3,0,11,3,0,5,3,31,19,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(11776+i.val)+1;let w:=fs[i.val]!;z∈bucket94208w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose94208w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:94208≤z) (hi:z<95232) : ∃ A∈bucket94208w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11776,by omega⟩
  have eq : 8*(11776+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
