import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket33792w1024:List RootData:=[⟨33809,29431594893900⟩,⟨33857,14554818347937⟩,⟨33889,11663084458210⟩,⟨33937,15880407989427⟩,⟨33961,2720717541973⟩,⟨34033,27215021611805⟩,⟨34057,8715873827009⟩,⟨34129,24932179547167⟩,⟨34217,22868864740657⟩,⟨34273,28325115942479⟩,⟨34297,33450655469508⟩,⟨34313,16951932243990⟩,⟨34337,12977929721657⟩,⟨34361,14902951776003⟩,⟨34369,20842966914740⟩,⟨34457,37882113832057⟩,⟨34513,9950733066548⟩,⟨34537,30994331815637⟩,⟨34649,4406478807618⟩,⟨34673,1516160455199⟩,⟨34721,17088978576881⟩,⟨34729,14093624188109⟩]
private def fs:Array ℕ:=#[47,3,0,7,3,23,43,3,0,5,3,17,0,3,5,11,3,7,0,3,19,0,3,61,5,3,11,71,3,5,0,3,79,0,3,13,173,3,7,5,3,149,0,3,5,7,3,47,11,3,31,23,3,0,5,3,97,29,3,5,0,3,17,0,3,0,7,3,0,5,3,0,0,3,5,163,3,19,127,3,7,11,3,0,5,3,29,7,3,5,0,3,11,0,3,109,17,3,71,5,3,7,53,3,5,59,3,0,7,3,0,79,3,13,5,3,0,0,3,5,23,3,7,83,3,11,13,3]
private theorem table : ∀ i:Fin 128,let z:=8*(4224+i.val)+1;let w:=fs[i.val]!;z∈bucket33792w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose33792w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:33792≤z) (hi:z<34816) : ∃ A∈bucket33792w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4224,by omega⟩
  have eq : 8*(4224+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
