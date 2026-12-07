import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket120832w1024:List RootData:=[⟨120833,544361852615375⟩,⟨120889,1173787214910728⟩,⟨120929,803940340417814⟩,⟨120937,1104172146425873⟩,⟨120977,455531725156626⟩,⟨121001,1371008140198149⟩,⟨121081,21183935644919⟩,⟨121169,997531342037593⟩,⟨121313,1421614222604991⟩,⟨121321,1333083736744739⟩,⟨121369,905950413986707⟩,⟨121441,243551793154213⟩,⟨121553,551010099879660⟩,⟨121577,1644176491237318⟩,⟨121609,97237258627770⟩,⟨121633,455874609276057⟩,⟨121697,1467983156277673⟩,⟨121721,969503238188340⟩]
private def fs:Array ℕ:=#[0,7,3,11,5,3,109,0,3,5,13,3,0,0,3,7,73,3,0,5,3,0,7,3,5,11,3,19,17,3,41,0,3,83,5,3,7,89,3,5,97,3,0,7,3,17,19,3,43,5,3,31,29,3,5,173,3,7,11,3,0,0,3,67,5,3,157,0,3,5,233,3,167,23,3,13,0,3,7,5,3,29,31,3,5,7,3,53,13,3,0,11,3,0,5,3,17,0,3,5,0,3,11,19,3,281,7,3,0,5,3,0,41,3,5,109,3,263,47,3,7,349,3,61,5,3,37,7]
private theorem table : ∀ i:Fin 128,let z:=8*(15104+i.val)+1;let w:=fs[i.val]!;z∈bucket120832w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose120832w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:120832≤z) (hi:z<121856) : ∃ A∈bucket120832w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15104,by omega⟩
  have eq : 8*(15104+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
