import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket78848w1024:List RootData:=[⟨78857,196301705852063⟩,⟨78889,215511824059872⟩,⟨78929,225918669526087⟩,⟨78977,90367428917183⟩,⟨79153,405772208538208⟩,⟨79193,251421521517590⟩,⟨79201,159830458100097⟩,⟨79241,207092685078041⟩,⟨79273,320024790609651⟩,⟨79337,106391663403562⟩,⟨79393,235538656054921⟩,⟨79433,250658910687562⟩,⟨79481,234803969202032⟩,⟨79537,116415925519279⟩,⟨79561,312507230614040⟩,⟨79601,227867566361962⟩,⟨79609,349840584960190⟩,⟨79633,326965357214583⟩,⟨79657,312035711120923⟩,⟨79697,354745839872382⟩,⟨79769,433629312008746⟩,⟨79777,222918506689718⟩,⟨79801,462900338474538⟩,⟨79817,450858294202251⟩,⟨79841,396031194145309⟩]
private def fs:Array ℕ:=#[3,0,5,3,11,0,3,5,23,3,0,193,3,7,281,3,0,5,3,13,7,3,5,17,3,137,11,3,107,31,3,19,5,3,7,53,3,5,0,3,17,7,3,0,0,3,37,5,3,0,19,3,5,0,3,7,179,3,13,11,3,0,5,3,61,139,3,5,0,3,11,13,3,0,17,3,7,5,3,0,29,3,5,7,3,67,0,3,19,0,3,17,5,3,0,0,3,5,0,3,23,0,3,11,7,3,0,5,3,29,13,3,5,173,3,0,0,3,7,0,3,0,5,3,0,7,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(9856+i.val)+1;let w:=fs[i.val]!;z∈bucket78848w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose78848w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:78848≤z) (hi:z<79872) : ∃ A∈bucket78848w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-9856,by omega⟩
  have eq : 8*(9856+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
