import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket136192w1024:List RootData:=[⟨136193,440448580499192⟩,⟨136217,2018363921765646⟩,⟨136273,1926445295237444⟩,⟨136337,2360670052540989⟩,⟨136361,424570156250350⟩,⟨136393,1423531357920055⟩,⟨136417,1861017875758267⟩,⟨136481,836991946165386⟩,⟨136537,1270251252665837⟩,⟨136601,135677242567167⟩,⟨136649,1940965915402517⟩,⟨136657,1366264262278819⟩,⟨136753,1041123574390433⟩,⟨136769,2442907074788304⟩,⟨136777,375517818764632⟩,⟨136841,2356028023227336⟩,⟨136849,2547817173945635⟩,⟨136889,1607969425103153⟩,⟨136897,700471397962012⟩,⟨136993,1468973261237478⟩,⟨137089,1949491775528880⟩,⟨137153,468848725526884⟩,⟨137177,2432097120550015⟩,⟨137201,1778998688435305⟩,⟨137209,461504348396070⟩]
private def fs:Array ℕ:=#[0,13,3,0,5,3,7,19,3,5,0,3,17,7,3,271,23,3,0,5,3,0,31,3,5,0,3,7,0,3,11,47,3,61,5,3,0,41,3,5,13,3,311,0,3,19,17,3,7,5,3,0,11,3,5,7,3,0,0,3,97,103,3,11,5,3,13,73,3,5,0,3,0,0,3,29,7,3,41,5,3,0,0,3,5,11,3,0,0,3,7,269,3,37,5,3,11,7,3,5,0,3,19,181,3,13,43,3,23,5,3,7,0,3,5,31,3,241,7,3,0,19,3,0,5,3,0,0]
private theorem table : ∀ i:Fin 128,let z:=8*(17024+i.val)+1;let w:=fs[i.val]!;z∈bucket136192w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose136192w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:136192≤z) (hi:z<137216) : ∃ A∈bucket136192w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17024,by omega⟩
  have eq : 8*(17024+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
