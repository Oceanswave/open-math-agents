import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket133120w1024:List RootData:=[⟨133121,1930851558177591⟩,⟨133153,1475438348572262⟩,⟨133169,405558972001727⟩,⟨133201,726765252316691⟩,⟨133241,415349292080433⟩,⟨133321,114902849425271⟩,⟨133337,2142116638033599⟩,⟨133417,2365229959089877⟩,⟨133481,1618020883108766⟩,⟨133633,1991688281803582⟩,⟨133649,898147324839755⟩,⟨133657,1194194924889303⟩,⟨133673,2292676373627352⟩,⟨133697,1297627611904209⟩,⟨133769,944275997254356⟩,⟨133801,234227869092615⟩,⟨133873,257615579705684⟩,⟨133993,1211163711732870⟩,⟨134033,2121428744293087⟩,⟨134081,820302353011257⟩,⟨134089,866554438800720⟩,⟨134129,979047700543296⟩]
private def fs:Array ℕ:=#[0,67,3,5,0,3,0,11,3,23,0,3,7,5,3,0,227,3,5,7,3,13,17,3,29,0,3,0,5,3,19,197,3,5,13,3,71,0,3,17,7,3,317,5,3,0,131,3,5,19,3,11,41,3,7,23,3,223,5,3,13,7,3,5,0,3,0,0,3,0,37,3,0,5,3,7,173,3,5,59,3,0,7,3,11,0,3,19,5,3,17,137,3,5,0,3,7,257,3,13,157,3,151,5,3,109,11,3,5,0,3,29,13,3,0,311,3,7,5,3,0,0,3,5,7,3,0,31]
private theorem table : ∀ i:Fin 128,let z:=8*(16640+i.val)+1;let w:=fs[i.val]!;z∈bucket133120w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose133120w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:133120≤z) (hi:z<134144) : ∃ A∈bucket133120w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16640,by omega⟩
  have eq : 8*(16640+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
