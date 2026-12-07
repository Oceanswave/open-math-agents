import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket23552w1024:List RootData:=[⟨23561,7546805991808⟩,⟨23593,12080194210813⟩,⟨23609,5175674181773⟩,⟨23633,5220379065234⟩,⟨23689,11427541769763⟩,⟨23753,8619679296029⟩,⟨23761,8302612491702⟩,⟨23801,6237851250268⟩,⟨23833,4742569475217⟩,⟨23857,5803981636298⟩,⟨23873,8095834939011⟩,⟨23929,7983079293917⟩,⟨23977,5602910130698⟩,⟨23993,2203065830494⟩,⟨24001,12273384317966⟩,⟨24049,4463200684688⟩,⟨24097,11520787841753⟩,⟨24113,12827722282153⟩,⟨24121,8789808900145⟩,⟨24137,964095589661⟩,⟨24169,8597829303485⟩,⟨24281,665696986330⟩,⟨24329,9977093763009⟩,⟨24337,10123398329462⟩,⟨24473,3818967837726⟩,⟨24481,239566427331⟩]
private def fs:Array ℕ:=#[3,0,7,3,5,0,3,0,11,3,0,47,3,41,5,3,7,0,3,5,23,3,61,7,3,0,0,3,13,5,3,0,29,3,5,0,3,7,0,3,0,11,3,23,5,3,19,0,3,5,17,3,11,0,3,0,0,3,7,5,3,29,0,3,5,7,3,13,0,3,0,0,3,0,5,3,37,0,3,5,13,3,43,61,3,11,7,3,127,5,3,0,107,3,5,41,3,0,0,3,7,17,3,19,5,3,13,7,3,5,53,3,23,37,3,0,0,3,11,5,3,7,19,3,5,43,3,79]
private theorem table : ∀ i:Fin 128,let z:=8*(2944+i.val)+1;let w:=fs[i.val]!;z∈bucket23552w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose23552w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:23552≤z) (hi:z<24576) : ∃ A∈bucket23552w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-2944,by omega⟩
  have eq : 8*(2944+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
