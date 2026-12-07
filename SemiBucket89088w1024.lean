import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket89088w1024:List RootData:=[⟨89113,699148240930793⟩,⟨89137,126591739156867⟩,⟨89153,557587716745664⟩,⟨89209,484763914609875⟩,⟨89273,623691461715639⟩,⟨89329,321503649230969⟩,⟨89393,188606285735325⟩,⟨89417,445864704127220⟩,⟨89449,283466011549833⟩,⟨89513,405949556552328⟩,⟨89521,125170199264801⟩,⟨89561,393695772235643⟩,⟨89633,185122914222997⟩,⟨89657,12293816897565⟩,⟨89681,478780822565389⟩,⟨89689,117689641834970⟩,⟨89753,421682510959051⟩,⟨89809,581025029227772⟩,⟨89833,164573654469530⟩,⟨89849,194167611933213⟩,⟨89897,164862200424729⟩,⟨89977,582221052617611⟩,⟨90001,119159397193002⟩,⟨90017,367304350896130⟩,⟨90073,559766769422214⟩,⟨90089,392949700736851⟩]
private def fs:Array ℕ:=#[7,3,5,0,3,19,0,3,0,163,3,11,5,3,7,0,3,5,17,3,31,7,3,0,19,3,13,5,3,179,0,3,5,11,3,7,139,3,0,13,3,0,5,3,11,0,3,5,131,3,109,31,3,0,0,3,7,5,3,0,43,3,5,7,3,13,11,3,0,17,3,0,5,3,0,0,3,5,13,3,53,19,3,0,7,3,17,5,3,89,0,3,5,0,3,0,59,3,7,11,3,0,5,3,13,7,3,5,23,3,11,0,3,31,0,3,0,5,3,7,17,3,5,0,3,0,7,3]
private theorem table : ∀ i:Fin 128,let z:=8*(11136+i.val)+1;let w:=fs[i.val]!;z∈bucket89088w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose89088w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:89088≤z) (hi:z<90112) : ∃ A∈bucket89088w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11136,by omega⟩
  have eq : 8*(11136+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
