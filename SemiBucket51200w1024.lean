import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket51200w1024:List RootData:=[⟨51217,98410821979144⟩,⟨51241,27151395402847⟩,⟨51257,39561005920373⟩,⟨51329,70186374729989⟩,⟨51361,115529713961169⟩,⟨51449,121096591139353⟩,⟨51473,63882420341379⟩,⟨51481,56773036351699⟩,⟨51521,70729965518424⟩,⟨51577,2607326255942⟩,⟨51593,26732330779578⟩,⟨51673,72034674363231⟩,⟨51713,7007768069032⟩,⟨51721,124979263806296⟩,⟨51769,112125933227652⟩,⟨51817,18881442844462⟩,⟨51913,32780087137216⟩,⟨51929,106939827904966⟩,⟨51977,17699135685665⟩,⟨52009,134585242982053⟩,⟨52057,38169103795548⟩,⟨52081,80933206122226⟩,⟨52121,132981425521366⟩,⟨52153,39900327487765⟩,⟨52177,66738167017084⟩,⟨52201,84953928148600⟩]
private def fs:Array ℕ:=#[3,41,0,3,7,0,3,0,5,3,19,7,3,5,23,3,0,11,3,89,0,3,83,5,3,7,101,3,5,19,3,0,7,3,0,0,3,23,5,3,0,227,3,5,31,3,7,0,3,0,11,3,71,5,3,113,13,3,5,0,3,11,17,3,0,0,3,7,5,3,191,0,3,5,7,3,103,0,3,17,47,3,13,5,3,29,19,3,5,0,3,0,167,3,11,7,3,0,5,3,149,0,3,5,61,3,23,0,3,7,0,3,59,5,3,0,7,3,5,0,3,13,0,3,19,0,3,11]
private theorem table : ∀ i:Fin 128,let z:=8*(6400+i.val)+1;let w:=fs[i.val]!;z∈bucket51200w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose51200w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:51200≤z) (hi:z<52224) : ∃ A∈bucket51200w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6400,by omega⟩
  have eq : 8*(6400+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
