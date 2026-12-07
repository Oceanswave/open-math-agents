import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket58368w1024:List RootData:=[⟨58369,71934155021013⟩,⟨58393,135831578286562⟩,⟨58417,78802228064317⟩,⟨58441,155270290933659⟩,⟨58481,95314241186021⟩,⟨58537,55599019415149⟩,⟨58601,143120087654564⟩,⟨58657,40721938680010⟩,⟨58889,136409876084260⟩,⟨58897,131436826391496⟩,⟨58913,60202282727734⟩,⟨58921,96439414742061⟩,⟨58937,19465265892065⟩,⟨59009,60158054600046⟩,⟨59113,26058523978449⟩,⟨59209,18861835388784⟩,⟨59233,194079252578394⟩,⟨59273,3054895813062⟩,⟨59281,84901095965766⟩,⟨59369,37379916791586⟩,⟨59377,163754872700497⟩]
private def fs:Array ℕ:=#[0,3,5,0,3,13,0,3,71,0,3,7,5,3,0,23,3,5,7,3,107,0,3,11,157,3,19,5,3,0,29,3,5,17,3,223,0,3,23,7,3,79,5,3,13,11,3,5,41,3,17,53,3,7,127,3,11,5,3,29,7,3,5,113,3,0,0,3,0,0,3,0,5,3,7,109,3,5,11,3,0,7,3,13,17,3,73,5,3,11,37,3,5,0,3,7,13,3,149,67,3,17,5,3,53,0,3,5,0,3,179,11,3,0,0,3,7,5,3,137,79,3,5,7,3,0,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(7296+i.val)+1;let w:=fs[i.val]!;z∈bucket58368w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose58368w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:58368≤z) (hi:z<59392) : ∃ A∈bucket58368w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7296,by omega⟩
  have eq : 8*(7296+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
