import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket105472w1024:List RootData:=[⟨105529,462452280006727⟩,⟨105601,659727649893610⟩,⟨105649,571766879218946⟩,⟨105673,991944483720038⟩,⟨105761,262094453356213⟩,⟨105769,537463571110907⟩,⟨105817,155809371774829⟩,⟨105913,634651842758027⟩,⟨105929,805366283925035⟩,⟨105953,651314270906087⟩,⟨105977,729971432193723⟩,⟨106033,867776695456944⟩,⟨106121,795094650262425⟩,⟨106129,851766741343239⟩,⟨106217,975709495843976⟩,⟨106273,1018290482380100⟩,⟨106297,63851439316202⟩,⟨106321,858744601025682⟩,⟨106417,999442173564938⟩,⟨106433,187982326575195⟩,⟨106441,954425327603303⟩]
private def fs:Array ℕ:=#[29,313,3,7,5,3,13,0,3,5,7,3,229,71,3,23,0,3,31,5,3,149,0,3,5,0,3,17,19,3,61,7,3,43,5,3,0,0,3,5,67,3,11,0,3,7,53,3,37,5,3,113,7,3,5,0,3,0,13,3,0,17,3,0,5,3,7,227,3,5,0,3,173,7,3,11,43,3,17,5,3,0,0,3,5,19,3,7,89,3,103,61,3,0,5,3,131,11,3,5,0,3,157,0,3,41,0,3,7,5,3,31,17,3,5,7,3,97,0,3,0,0,3,13,5,3,233,83]
private theorem table : ∀ i:Fin 128,let z:=8*(13184+i.val)+1;let w:=fs[i.val]!;z∈bucket105472w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose105472w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:105472≤z) (hi:z<106496) : ∃ A∈bucket105472w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13184,by omega⟩
  have eq : 8*(13184+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
