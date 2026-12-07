import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket128000w1024:List RootData:=[⟨128033,358235064964752⟩,⟨128113,1845409300188561⟩,⟨128153,1185518953133100⟩,⟨128201,1828673304394364⟩,⟨128257,1044328455636123⟩,⟨128273,170157768334384⟩,⟨128321,833157459177667⟩,⟨128377,1542914734201925⟩,⟨128393,1883880652710716⟩,⟨128449,1250428666695783⟩,⟨128473,1631125510803664⟩,⟨128489,375382031786437⟩,⟨128521,1886429549025849⟩,⟨128657,1368879160861018⟩,⟨128761,424185288255642⟩,⟨128833,2010423528883359⟩,⟨128857,464206745553496⟩,⟨128873,746909215442312⟩,⟨128969,304425642006289⟩,⟨128993,1057761620419223⟩,⟨129001,297562636863242⟩]
private def fs:Array ℕ:=#[3,7,313,3,0,19,3,37,5,3,263,13,3,5,0,3,17,97,3,0,11,3,7,5,3,0,29,3,5,7,3,11,0,3,0,163,3,13,5,3,0,181,3,5,37,3,137,0,3,0,7,3,281,5,3,29,0,3,5,0,3,0,19,3,7,0,3,17,5,3,59,7,3,5,23,3,13,41,3,307,197,3,0,5,3,7,11,3,5,13,3,109,7,3,199,0,3,11,5,3,19,17,3,5,0,3,7,0,3,0,359,3,157,5,3,13,31,3,5,11,3,0,101,3,0,0,3,7]
private theorem table : ∀ i:Fin 128,let z:=8*(16000+i.val)+1;let w:=fs[i.val]!;z∈bucket128000w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose128000w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:128000≤z) (hi:z<129024) : ∃ A∈bucket128000w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16000,by omega⟩
  have eq : 8*(16000+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
