import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket93184w1024:List RootData:=[⟨93241,499861517970903⟩,⟨93257,727249975930405⟩,⟨93281,636969090551335⟩,⟨93329,661733370252397⟩,⟨93337,296434684236669⟩,⟨93377,64814725549690⟩,⟨93481,272873350440558⟩,⟨93497,335015577933280⟩,⟨93529,49515244908419⟩,⟨93553,12117189627337⟩,⟨93601,518329663559026⟩,⟨93761,677929892122282⟩,⟨93809,209179276766103⟩,⟨93889,366860881133647⟩,⟨93913,172734836676260⟩,⟨93937,410261488975565⟩,⟨94009,292897612359572⟩,⟨94033,381872738803063⟩,⟨94049,176928823409982⟩,⟨94057,627807522140985⟩,⟨94121,517179322478097⟩,⟨94153,118410764481963⟩,⟨94169,511619815142431⟩,⟨94201,172107729718319⟩]
private def fs:Array ℕ:=#[5,41,3,83,31,3,7,0,3,0,5,3,0,7,3,5,11,3,0,0,3,13,89,3,0,5,3,7,29,3,5,233,3,17,7,3,211,0,3,0,5,3,41,0,3,5,0,3,7,11,3,173,0,3,179,5,3,29,71,3,5,283,3,19,43,3,31,17,3,7,5,3,0,13,3,5,7,3,0,23,3,103,11,3,17,5,3,269,0,3,5,0,3,11,0,3,47,7,3,13,5,3,23,0,3,5,0,3,0,0,3,7,13,3,73,5,3,0,7,3,5,0,3,0,41,3,11,0]
private theorem table : ∀ i:Fin 128,let z:=8*(11648+i.val)+1;let w:=fs[i.val]!;z∈bucket93184w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose93184w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:93184≤z) (hi:z<94208) : ∃ A∈bucket93184w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11648,by omega⟩
  have eq : 8*(11648+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
