import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket80896w1024:List RootData:=[⟨80897,405699346738088⟩,⟨80929,135949744649105⟩,⟨80953,47076217399553⟩,⟨81001,460048270845296⟩,⟨81017,199486786268241⟩,⟨81041,264111469517673⟩,⟨81049,506443043099271⟩,⟨81097,108768010135198⟩,⟨81233,363063826729856⟩,⟨81281,231340614056448⟩,⟨81353,130559387176995⟩,⟨81401,513883847469701⟩,⟨81409,462752412980848⟩,⟨81457,249384370994750⟩,⟨81553,408313206749811⟩,⟨81569,370690209333033⟩,⟨81649,285263286314343⟩,⟨81689,527162781906972⟩,⟨81737,230448189017115⟩,⟨81761,484618557471237⟩,⟨81769,405365826477682⟩,⟨81817,123325132066944⟩]
private def fs:Array ℕ:=#[0,5,3,19,0,3,5,0,3,7,13,3,11,0,3,0,5,3,0,0,3,5,17,3,131,0,3,29,23,3,7,5,3,277,11,3,5,7,3,17,241,3,0,137,3,11,5,3,0,13,3,5,31,3,167,163,3,0,7,3,19,5,3,0,0,3,5,11,3,79,0,3,7,17,3,13,5,3,11,7,3,5,0,3,0,29,3,139,13,3,17,5,3,7,0,3,5,23,3,0,7,3,41,71,3,0,5,3,0,0,3,5,263,3,7,0,3,19,223,3,23,5,3,37,17,3,5,13]
private theorem table : ∀ i:Fin 128,let z:=8*(10112+i.val)+1;let w:=fs[i.val]!;z∈bucket80896w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose80896w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:80896≤z) (hi:z<81920) : ∃ A∈bucket80896w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10112,by omega⟩
  have eq : 8*(10112+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
