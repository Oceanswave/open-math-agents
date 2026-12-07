import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket37888w1024:List RootData:=[⟨37889,12524142216879⟩,⟨37897,43870029088906⟩,⟨37993,15140957342070⟩,⟨38113,1858742033481⟩,⟨38153,6963266283445⟩,⟨38177,13011133083674⟩,⟨38201,14011892546183⟩,⟨38273,17263906418828⟩,⟨38281,28750246215190⟩,⟨38321,12275209225113⟩,⟨38329,42557028246781⟩,⟨38377,3168437671813⟩,⟨38393,54420780053500⟩,⟨38449,16463936073825⟩,⟨38561,38201427671280⟩,⟨38569,42955319027221⟩,⟨38593,43260535591739⟩,⟨38609,14951563049392⟩,⟨38713,55869252625138⟩,⟨38729,28097833361151⟩,⟨38737,27652069276502⟩,⟨38833,18137271673560⟩,⟨38873,43493026364607⟩]
private def fs:Array ℕ:=#[0,0,3,31,13,3,59,5,3,7,43,3,5,0,3,191,7,3,73,109,3,19,5,3,113,41,3,5,0,3,7,11,3,0,31,3,0,5,3,0,19,3,5,13,3,23,67,3,0,0,3,7,5,3,0,0,3,5,7,3,17,0,3,0,11,3,41,5,3,13,0,3,5,79,3,11,137,3,19,7,3,89,5,3,0,0,3,5,0,3,0,23,3,7,17,3,29,5,3,47,7,3,5,0,3,0,0,3,11,83,3,17,5,3,7,197,3,5,0,3,53,7,3,0,59,3,97,5]
private theorem table : ∀ i:Fin 128,let z:=8*(4736+i.val)+1;let w:=fs[i.val]!;z∈bucket37888w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose37888w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:37888≤z) (hi:z<38912) : ∃ A∈bucket37888w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4736,by omega⟩
  have eq : 8*(4736+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
