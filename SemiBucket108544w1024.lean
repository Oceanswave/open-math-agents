import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket108544w1024:List RootData:=[⟨108553,707815916728996⟩,⟨108649,987461799221080⟩,⟨108761,1128875303295565⟩,⟨108769,94867836712857⟩,⟨108793,670309785476636⟩,⟨108881,849916002814448⟩,⟨108929,938287521785401⟩,⟨108961,929238860060721⟩,⟨109001,1226516172948112⟩,⟨109049,797770441461461⟩,⟨109073,723928954423156⟩,⟨109097,791110588318551⟩,⟨109121,507506032887744⟩,⟨109169,1159956202669550⟩,⟨109201,240156036133221⟩,⟨109297,1280993700208718⟩,⟨109313,1101147274654051⟩,⟨109321,80545804337399⟩,⟨109433,87820137857662⟩,⟨109441,1093640684092109⟩,⟨109481,263637464149435⟩,⟨109537,252155873980998⟩]
private def fs:Array ℕ:=#[5,0,3,151,7,3,31,223,3,47,5,3,13,0,3,5,109,3,7,73,3,11,23,3,19,5,3,0,0,3,5,0,3,53,17,3,43,31,3,7,5,3,0,11,3,5,7,3,0,41,3,13,0,3,11,5,3,0,67,3,5,107,3,0,13,3,0,7,3,0,5,3,0,61,3,5,11,3,0,43,3,7,0,3,149,5,3,11,7,3,5,23,3,293,0,3,0,0,3,31,5,3,7,13,3,5,139,3,37,7,3,0,0,3,23,5,3,0,103,3,5,97,3,7,0,3,71,331]
private theorem table : ∀ i:Fin 128,let z:=8*(13568+i.val)+1;let w:=fs[i.val]!;z∈bucket108544w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose108544w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:108544≤z) (hi:z<109568) : ∃ A∈bucket108544w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13568,by omega⟩
  have eq : 8*(13568+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
