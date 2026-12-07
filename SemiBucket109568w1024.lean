import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket109568w1024:List RootData:=[⟨109609,938724236008002⟩,⟨109673,1260343731387820⟩,⟨109721,142073372938940⟩,⟨109793,563131026839149⟩,⟨109841,145083338403325⟩,⟨109849,838636631753471⟩,⟨109873,121111068173974⟩,⟨109897,1027942524142531⟩,⟨109913,50064411357721⟩,⟨109937,785717991457714⟩,⟨109961,1066079011796169⟩,⟨110017,46711208018712⟩,⟨110129,1098439614410295⟩,⟨110161,281594333959982⟩,⟨110233,1281696483806932⟩,⟨110273,1331462266890123⟩,⟨110281,757657848232502⟩,⟨110321,1262426229777560⟩,⟨110441,1046053872705040⟩,⟨110569,412401700113293⟩]
private def fs:Array ℕ:=#[3,13,5,3,127,0,3,5,17,3,19,53,3,0,11,3,7,5,3,0,197,3,5,7,3,11,151,3,0,19,3,193,5,3,0,0,3,5,0,3,13,0,3,0,7,3,0,5,3,0,277,3,5,13,3,23,0,3,7,17,3,157,5,3,31,7,3,5,29,3,0,241,3,59,0,3,17,5,3,7,11,3,5,0,3,41,7,3,0,0,3,11,5,3,0,31,3,5,211,3,7,23,3,101,113,3,109,5,3,0,17,3,5,11,3,313,47,3,13,79,3,7,5,3,11,0,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(13696+i.val)+1;let w:=fs[i.val]!;z∈bucket109568w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose109568w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:109568≤z) (hi:z<110592) : ∃ A∈bucket109568w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13696,by omega⟩
  have eq : 8*(13696+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
