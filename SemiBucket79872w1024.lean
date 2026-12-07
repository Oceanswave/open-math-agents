import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket79872w1024:List RootData:=[⟨79873,311656536856124⟩,⟨79889,194121276259422⟩,⟨80153,266908045113107⟩,⟨80177,378050086913496⟩,⟨80209,419952696891240⟩,⟨80233,321676912339755⟩,⟨80273,475271911117045⟩,⟨80329,156816219776148⟩,⟨80369,272552268973178⟩,⟨80449,334621207068211⟩,⟨80473,437284208598186⟩,⟨80489,494290772314728⟩,⟨80513,418168680511856⟩,⟨80537,71216678044703⟩,⟨80657,86893665254433⟩,⟨80681,452050129610036⟩,⟨80713,231640166815679⟩,⟨80737,341096702220299⟩,⟨80761,66762742372517⟩,⟨80777,220530585710490⟩,⟨80809,508352227338369⟩,⟨80833,221661038815504⟩,⟨80849,408947839512559⟩]
private def fs:Array ℕ:=#[0,3,0,109,3,157,229,3,11,5,3,7,211,3,5,167,3,19,7,3,163,13,3,223,5,3,73,283,3,5,11,3,7,127,3,0,19,3,0,5,3,11,0,3,5,0,3,13,17,3,0,43,3,7,5,3,31,0,3,5,7,3,0,11,3,17,37,3,29,5,3,257,0,3,5,0,3,0,101,3,0,7,3,0,5,3,13,23,3,5,83,3,149,19,3,7,11,3,0,5,3,0,7,3,5,0,3,11,0,3,23,0,3,0,5,3,7,0,3,5,0,3,0,7,3,13,29,3]
private theorem table : ∀ i:Fin 128,let z:=8*(9984+i.val)+1;let w:=fs[i.val]!;z∈bucket79872w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose79872w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:79872≤z) (hi:z<80896) : ∃ A∈bucket79872w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9984,by omega⟩
  have eq : 8*(9984+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
