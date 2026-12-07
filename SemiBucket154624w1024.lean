import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket154624w1024:List RootData:=[⟨154681,766950235231612⟩,⟨154753,289489672091914⟩,⟨154769,3661951930651382⟩,⟨154841,2035554962767498⟩,⟨154849,568828979795981⟩,⟨154873,1896486264732907⟩,⟨154897,842348407976502⟩,⟨154937,365824516747791⟩,⟨155009,1251242140210277⟩,⟨155017,59627837961766⟩,⟨155081,3325179868061422⟩,⟨155137,3501070332105023⟩,⟨155153,3649131643149299⟩,⟨155161,3027210827848038⟩,⟨155201,3287273232167127⟩,⟨155209,474370145345842⟩,⟨155377,2504592618658868⟩,⟨155473,2138057761501353⟩,⟨155521,1831935795005258⟩,⟨155537,1421748742018947⟩,⟨155569,3652785300121403⟩,⟨155593,370989402496368⟩,⟨155609,1170567262940966⟩]
private def fs:Array ℕ:=#[5,239,3,11,29,3,137,0,3,37,5,3,7,359,3,5,0,3,0,7,3,19,283,3,13,5,3,0,0,3,5,0,3,7,0,3,11,13,3,0,5,3,83,31,3,5,37,3,0,0,3,229,227,3,7,5,3,0,11,3,5,7,3,13,0,3,0,0,3,11,5,3,0,0,3,5,13,3,19,107,3,23,7,3,97,5,3,127,17,3,5,11,3,251,0,3,7,19,3,73,5,3,11,7,3,5,0,3,61,131,3,41,0,3,0,5,3,7,0,3,5,0,3,0,7,3,103,23]
private theorem table : ∀ i:Fin 128,let z:=8*(19328+i.val)+1;let w:=fs[i.val]!;z∈bucket154624w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose154624w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:154624≤z) (hi:z<155648) : ∃ A∈bucket154624w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19328,by omega⟩
  have eq : 8*(19328+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
