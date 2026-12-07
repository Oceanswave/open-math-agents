import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket56320w1024:List RootData:=[⟨56369,148339868933779⟩,⟨56377,76648099756414⟩,⟨56393,19060202627538⟩,⟨56401,102282028843854⟩,⟨56417,82368936574255⟩,⟨56473,43923049456322⟩,⟨56489,46911755684340⟩,⟨56569,143920658742916⟩,⟨56633,51860026405485⟩,⟨56681,159495641359177⟩,⟨56713,76797686405342⟩,⟨56737,51778154548257⟩,⟨56809,28374445587660⟩,⟨56857,78220638223379⟩,⟨56873,123809017407187⟩,⟨56897,54592672972253⟩,⟨56921,89837701587430⟩,⟨56929,172571348705383⟩,⟨56993,62135668603743⟩,⟨57041,165040605562409⟩,⟨57073,149449538324796⟩,⟨57089,102516945964240⟩,⟨57097,119100710882973⟩,⟨57193,2719945923383⟩,⟨57241,58958708769706⟩,⟨57329,37685693386041⟩]
private def fs:Array ℕ:=#[17,7,3,5,11,3,0,0,3,0,0,3,0,5,3,7,19,3,5,0,3,0,7,3,31,29,3,13,5,3,163,0,3,5,17,3,7,11,3,0,13,3,53,5,3,0,83,3,5,0,3,17,0,3,19,31,3,7,5,3,79,0,3,5,7,3,13,0,3,0,11,3,0,5,3,0,0,3,5,13,3,11,227,3,0,7,3,23,5,3,0,89,3,5,0,3,0,0,3,7,239,3,17,5,3,13,7,3,5,0,3,19,29,3,11,0,3,31,5,3,7,59,3,5,37,3,0,7]
private theorem table : ∀ i:Fin 128,let z:=8*(7040+i.val)+1;let w:=fs[i.val]!;z∈bucket56320w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose56320w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:56320≤z) (hi:z<57344) : ∃ A∈bucket56320w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7040,by omega⟩
  have eq : 8*(7040+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
