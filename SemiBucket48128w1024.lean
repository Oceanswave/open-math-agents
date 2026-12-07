import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket48128w1024:List RootData:=[⟨48193,80963321809496⟩,⟨48281,12434192073595⟩,⟨48313,83875537879742⟩,⟨48337,10592556269206⟩,⟨48353,32073057730416⟩,⟨48409,52772778408324⟩,⟨48449,50557699173297⟩,⟨48473,65968716988922⟩,⟨48481,89118630111024⟩,⟨48497,71935761571692⟩,⟨48593,39829748355959⟩,⟨48649,71767844799810⟩,⟨48673,49552332825164⟩,⟨48761,40759686720016⟩,⟨48809,77314586764658⟩,⟨48817,70734798477033⟩,⟨48857,97492042791094⟩,⟨48889,95311125334887⟩,⟨48953,59875809397439⟩,⟨49009,17676737719464⟩,⟨49033,92827487911896⟩,⟨49057,88739431070033⟩,⟨49081,10391015883964⟩,⟨49121,44861638806361⟩]
private def fs:Array ℕ:=#[3,37,5,3,17,11,3,5,0,3,7,13,3,139,19,3,11,5,3,0,43,3,5,0,3,31,0,3,0,137,3,7,5,3,29,0,3,5,7,3,0,47,3,0,0,3,0,5,3,11,13,3,5,23,3,17,31,3,0,7,3,61,5,3,127,0,3,5,0,3,181,11,3,7,83,3,13,5,3,0,7,3,5,59,3,0,0,3,47,13,3,0,5,3,7,0,3,5,41,3,113,7,3,0,11,3,17,5,3,19,0,3,5,0,3,7,0,3,31,0,3,29,5,3,0,73,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(6016+i.val)+1;let w:=fs[i.val]!;z∈bucket48128w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose48128w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:48128≤z) (hi:z<49152) : ∃ A∈bucket48128w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6016,by omega⟩
  have eq : 8*(6016+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
