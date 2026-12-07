import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket28672w1024:List RootData:=[⟨28697,21842937735487⟩,⟨28729,21260680454944⟩,⟨28753,1303751018673⟩,⟨28793,13806555490520⟩,⟨28817,13616063370208⟩,⟨28921,11402439020266⟩,⟨28961,13396474649195⟩,⟨29009,21798889352726⟩,⟨29017,11411620633100⟩,⟨29033,11683280128059⟩,⟨29129,15815004961740⟩,⟨29137,19579325911295⟩,⟨29153,10720619276196⟩,⟨29201,23614856135276⟩,⟨29209,16865025052481⟩,⟨29297,5265352076753⟩,⟨29401,5381617779365⟩,⟨29473,18077690611142⟩,⟨29537,22271019523785⟩,⟨29569,14509289665212⟩,⟨29633,19680102744683⟩,⟨29641,19021227482281⟩]
private def fs:Array ℕ:=#[53,23,3,0,5,3,7,0,3,5,0,3,13,7,3,0,83,3,0,5,3,151,17,3,5,13,3,7,11,3,29,0,3,19,5,3,0,59,3,5,79,3,0,0,3,0,113,3,7,5,3,13,19,3,5,7,3,0,0,3,0,11,3,163,5,3,0,0,3,5,23,3,11,17,3,73,7,3,0,5,3,109,139,3,5,149,3,43,29,3,7,0,3,23,5,3,59,7,3,5,0,3,37,13,3,11,53,3,0,5,3,7,0,3,5,101,3,29,7,3,0,0,3,47,5,3,67,11]
private theorem table : ∀ i:Fin 128,let z:=8*(3584+i.val)+1;let w:=fs[i.val]!;z∈bucket28672w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose28672w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:28672≤z) (hi:z<29696) : ∃ A∈bucket28672w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3584,by omega⟩
  have eq : 8*(3584+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
