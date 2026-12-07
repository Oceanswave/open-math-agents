import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket50176w1024:List RootData:=[⟨50177,116507082480896⟩,⟨50273,110142434537070⟩,⟨50321,122116269328311⟩,⟨50329,110539073659078⟩,⟨50377,86176809499917⟩,⟨50417,65839181627925⟩,⟨50441,71411007147560⟩,⟨50497,103860014215766⟩,⟨50513,6015561608707⟩,⟨50593,4808459586753⟩,⟨50753,36406160494150⟩,⟨50777,2223302993673⟩,⟨50833,18864464955193⟩,⟨50849,92373707607819⟩,⟨50857,97502092832338⟩,⟨50873,67814193055585⟩,⟨50929,52767481029045⟩,⟨50969,75364666535498⟩,⟨50993,13423776356933⟩,⟨51001,128050640858068⟩,⟨51137,107255880539227⟩,⟨51169,3979223096406⟩,⟨51193,5278639853308⟩]
private def fs:Array ℕ:=#[0,5,3,17,23,3,5,191,3,109,29,3,0,7,3,13,5,3,0,0,3,5,43,3,11,0,3,7,13,3,0,5,3,0,7,3,5,17,3,29,0,3,0,19,3,97,5,3,7,61,3,5,0,3,13,7,3,11,89,3,179,5,3,59,173,3,5,13,3,7,113,3,0,23,3,0,5,3,37,11,3,5,0,3,0,0,3,0,17,3,7,5,3,13,0,3,5,7,3,0,19,3,0,0,3,17,5,3,43,71,3,5,11,3,47,37,3,79,7,3,0,5,3,11,0,3,5,0]
private theorem table : ∀ i:Fin 128,let z:=8*(6272+i.val)+1;let w:=fs[i.val]!;z∈bucket50176w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose50176w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:50176≤z) (hi:z<51200) : ∃ A∈bucket50176w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6272,by omega⟩
  have eq : 8*(6272+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
