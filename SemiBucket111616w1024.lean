import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket111616w1024:List RootData:=[⟨111641,1089196240799176⟩,⟨111697,229497664490005⟩,⟨111721,556948927578409⟩,⟨111833,1352081029582375⟩,⟨111857,1019213668696982⟩,⟨111913,128052123102924⟩,⟨111953,979815076648825⟩,⟨111977,479550476697058⟩,⟨112097,46404179332792⟩,⟨112121,634823374247366⟩,⟨112129,136124142955329⟩,⟨112153,1193119078126017⟩,⟨112241,919584838359457⟩,⟨112249,160891399537715⟩,⟨112289,875199322061596⟩,⟨112297,779473778772586⟩,⟨112337,527912141266598⟩,⟨112361,278121356414806⟩,⟨112481,961610542389512⟩,⟨112577,138282452772305⟩,⟨112601,532186498532822⟩]
private def fs:Array ℕ:=#[11,5,3,0,311,3,5,17,3,67,0,3,7,0,3,29,5,3,13,7,3,5,11,3,17,31,3,0,97,3,0,5,3,7,41,3,5,0,3,19,7,3,0,103,3,0,5,3,47,101,3,5,23,3,7,11,3,13,17,3,0,5,3,0,0,3,5,0,3,223,13,3,151,29,3,7,5,3,0,0,3,5,7,3,0,0,3,31,11,3,0,5,3,0,37,3,5,71,3,11,79,3,29,7,3,107,5,3,0,13,3,5,59,3,131,19,3,7,31,3,0,5,3,0,7,3,5,163]
private theorem table : ∀ i:Fin 128,let z:=8*(13952+i.val)+1;let w:=fs[i.val]!;z∈bucket111616w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose111616w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:111616≤z) (hi:z<112640) : ∃ A∈bucket111616w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13952,by omega⟩
  have eq : 8*(13952+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
