import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket135168w1024:List RootData:=[⟨135193,2072691675717215⟩,⟨135209,637499703254217⟩,⟨135241,1773248948259204⟩,⟨135257,1094859251145289⟩,⟨135281,1816914932588313⟩,⟨135329,1109997174695601⟩,⟨135353,1532126064149003⟩,⟨135409,2072268388918864⟩,⟨135433,1090877028162032⟩,⟨135449,868792847189193⟩,⟨135497,494981647069071⟩,⟨135593,1027214233447242⟩,⟨135601,2102268174201077⟩,⟨135617,970178715273024⟩,⟨135649,364643069546779⟩,⟨135697,1400930539916118⟩,⟨135721,2013518418930046⟩,⟨135841,646513703748399⟩,⟨135913,199744767022492⟩,⟨135929,2352516630953753⟩,⟨135937,1794536622762777⟩,⟨135977,47263165213446⟩,⟨136033,683615389499779⟩,⟨136057,1158407573441532⟩,⟨136177,2276732035333307⟩]
private def fs:Array ℕ:=#[29,3,5,0,3,0,23,3,7,0,3,0,5,3,0,7,3,5,47,3,0,17,3,0,223,3,11,5,3,7,0,3,5,0,3,0,7,3,13,61,3,0,5,3,53,313,3,5,11,3,7,13,3,0,0,3,0,5,3,11,0,3,5,211,3,47,0,3,113,0,3,7,5,3,349,23,3,5,7,3,67,11,3,41,0,3,103,5,3,17,13,3,5,0,3,0,0,3,23,7,3,0,5,3,307,43,3,5,0,3,37,0,3,7,11,3,13,5,3,31,7,3,5,17,3,11,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(16896+i.val)+1;let w:=fs[i.val]!;z∈bucket135168w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose135168w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:135168≤z) (hi:z<136192) : ∃ A∈bucket135168w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16896,by omega⟩
  have eq : 8*(16896+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
