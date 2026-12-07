import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket163840w1024:List RootData:=[⟨163841,228152688750757⟩,⟨163993,2449499361148880⟩,⟨164057,2521609126315797⟩,⟨164089,3379841246310838⟩,⟨164113,2863729856940410⟩,⟨164201,4094309756939065⟩,⟨164209,2429822415398041⟩,⟨164233,1380654087131805⟩,⟨164249,3694042603456285⟩,⟨164321,3245201581094303⟩,⟨164377,2888299619428626⟩,⟨164449,4236555350964255⟩,⟨164513,953414154947497⟩,⟨164569,2161268485605355⟩,⟨164617,999360938871988⟩,⟨164729,4213125099188159⟩,⟨164809,131139527210755⟩]
private def fs:Array ℕ:=#[0,7,3,5,37,3,11,17,3,19,23,3,29,5,3,7,13,3,5,0,3,401,7,3,17,41,3,0,5,3,71,0,3,5,0,3,7,151,3,11,167,3,13,5,3,0,0,3,5,0,3,0,83,3,61,13,3,7,5,3,0,11,3,5,7,3,19,0,3,31,29,3,11,5,3,17,0,3,5,23,3,13,271,3,0,7,3,137,5,3,43,0,3,5,11,3,97,0,3,7,31,3,23,5,3,11,7,3,5,17,3,0,257,3,67,37,3,53,5,3,7,0,3,5,191,3,17,7]
private theorem table : ∀ i:Fin 128,let z:=8*(20480+i.val)+1;let w:=fs[i.val]!;z∈bucket163840w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose163840w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:163840≤z) (hi:z<164864) : ∃ A∈bucket163840w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20480,by omega⟩
  have eq : 8*(20480+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
