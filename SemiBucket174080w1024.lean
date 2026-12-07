import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket174080w1024:List RootData:=[⟨174121,4460948626856880⟩,⟨174137,654022649300943⟩,⟨174169,4939384772587869⟩,⟨174241,4782048833730016⟩,⟨174257,5028102118322624⟩,⟨174281,2495578531298404⟩,⟨174289,2263875411524300⟩,⟨174329,5167513163078352⟩,⟨174337,3677899722717870⟩,⟨174457,875458746083419⟩,⟨174481,2218361070199451⟩,⟨174569,4884571270451225⟩,⟨174617,5117860046425238⟩,⟨174649,2631061885722645⟩,⟨174673,4272380429723010⟩,⟨174721,4724538249968151⟩,⟨174737,3941828004456818⟩,⟨174761,1053213837438248⟩,⟨174929,1838116871636939⟩,⟨175081,4291688698553823⟩]
private def fs:Array ℕ:=#[3,107,7,3,157,0,3,0,5,3,13,0,3,5,43,3,7,83,3,17,0,3,0,5,3,0,0,3,5,31,3,0,0,3,79,11,3,7,5,3,19,23,3,5,7,3,11,0,3,13,0,3,211,5,3,61,37,3,5,19,3,0,13,3,23,7,3,0,5,3,17,0,3,5,0,3,73,97,3,7,0,3,0,5,3,0,7,3,5,47,3,31,59,3,359,29,3,19,5,3,7,11,3,5,17,3,0,7,3,53,23,3,11,5,3,139,19,3,5,101,3,7,31,3,29,0,3,13]
private theorem table : ∀ i:Fin 128,let z:=8*(21760+i.val)+1;let w:=fs[i.val]!;z∈bucket174080w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose174080w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:174080≤z) (hi:z<175104) : ∃ A∈bucket174080w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-21760,by omega⟩
  have eq : 8*(21760+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
