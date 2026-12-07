import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket68608w1024:List RootData:=[⟨68633,258015341845036⟩,⟨68713,176705758923175⟩,⟨68729,312055587431140⟩,⟨68737,2089690785177⟩,⟨68777,123860555814537⟩,⟨68881,240809556149067⟩,⟨68897,177759794648301⟩,⟨68993,300969484163885⟩,⟨69001,29754543643535⟩,⟨69073,320178374484040⟩,⟨69193,176475790085056⟩,⟨69233,222053804288112⟩,⟨69257,195054920332933⟩,⟨69313,331443384291500⟩,⟨69337,19164022713932⟩,⟨69401,25176677433674⟩,⟨69457,251931473558803⟩,⟨69473,333407699380197⟩,⟨69481,59523732516489⟩,⟨69497,320787776861676⟩,⟨69593,309134866778700⟩]
private def fs:Array ℕ:=#[19,59,3,0,83,3,71,5,3,173,149,3,5,0,3,0,0,3,197,7,3,0,5,3,107,13,3,5,17,3,11,37,3,7,0,3,0,5,3,41,7,3,5,53,3,17,23,3,0,0,3,13,5,3,7,29,3,5,0,3,59,7,3,11,13,3,47,5,3,23,263,3,5,0,3,7,19,3,0,17,3,0,5,3,29,11,3,5,0,3,13,0,3,223,139,3,7,5,3,0,31,3,5,7,3,37,0,3,0,0,3,0,5,3,19,23,3,5,11,3,73,41,3,0,7,3,43,5]
private theorem table : ∀ i:Fin 128,let z:=8*(8576+i.val)+1;let w:=fs[i.val]!;z∈bucket68608w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose68608w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:68608≤z) (hi:z<69632) : ∃ A∈bucket68608w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8576,by omega⟩
  have eq : 8*(8576+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
