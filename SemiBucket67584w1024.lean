import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket67584w1024:List RootData:=[⟨67601,149607409732572⟩,⟨67777,302489531740318⟩,⟨67801,103354363195613⟩,⟨67961,60661916599581⟩,⟨67993,122203884454498⟩,⟨68041,226715447145398⟩,⟨68113,82183637651690⟩,⟨68161,300133967860602⟩,⟨68209,176218428688576⟩,⟨68281,161327779532369⟩,⟨68329,57225777345918⟩,⟨68449,288570961331700⟩,⟨68473,193143554161482⟩,⟨68489,85628947271025⟩,⟨68521,274602392509515⟩]
private def fs:Array ℕ:=#[5,3,0,17,3,5,47,3,61,29,3,31,53,3,7,5,3,241,89,3,5,7,3,13,0,3,11,0,3,73,5,3,179,19,3,5,13,3,29,43,3,113,7,3,41,5,3,0,11,3,5,0,3,47,17,3,7,0,3,11,5,3,13,7,3,5,0,3,193,61,3,17,0,3,79,5,3,7,0,3,5,11,3,139,7,3,67,0,3,163,5,3,11,0,3,5,29,3,7,101,3,13,73,3,31,5,3,89,0,3,5,0,3,0,11,3,131,0,3,7,5,3,17,191,3,5,7,3]
private theorem table : ∀ i:Fin 128,let z:=8*(8448+i.val)+1;let w:=fs[i.val]!;z∈bucket67584w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose67584w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:67584≤z) (hi:z<68608) : ∃ A∈bucket67584w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8448,by omega⟩
  have eq : 8*(8448+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
