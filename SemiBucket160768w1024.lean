import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket160768w1024:List RootData:=[⟨160817,1152906589795876⟩,⟨160841,2053062240639753⟩,⟨160969,248374507875491⟩,⟨161009,89418946787476⟩,⟨161017,1232060220885273⟩,⟨161033,3496655530084021⟩,⟨161137,218677442253564⟩,⟨161201,271700298760635⟩,⟨161233,3975256673494683⟩,⟨161281,1549080450493194⟩,⟨161377,4109767704652384⟩,⟨161521,2778843149050184⟩,⟨161561,2497743101597693⟩,⟨161569,86842780353679⟩,⟨161641,2244456940633393⟩,⟨161729,2191355607937310⟩,⟨161753,2312048996770547⟩,⟨161761,807651027161106⟩]
private def fs:Array ℕ:=#[7,43,3,23,401,3,0,5,3,0,13,3,5,19,3,349,11,3,37,29,3,7,5,3,53,0,3,5,7,3,0,0,3,0,17,3,13,5,3,79,41,3,5,367,3,59,0,3,29,7,3,17,5,3,0,37,3,5,0,3,11,47,3,7,0,3,101,5,3,353,7,3,5,317,3,13,0,3,251,103,3,31,5,3,7,17,3,5,13,3,167,7,3,11,0,3,67,5,3,0,0,3,5,283,3,7,29,3,19,0,3,139,5,3,13,11,3,5,23,3,0,197,3,0,0,3,7,5]
private theorem table : ∀ i:Fin 128,let z:=8*(20096+i.val)+1;let w:=fs[i.val]!;z∈bucket160768w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose160768w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:160768≤z) (hi:z<161792) : ∃ A∈bucket160768w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20096,by omega⟩
  have eq : 8*(20096+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
