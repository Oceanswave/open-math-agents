import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket82944w1024:List RootData:=[⟨83009,83586685587051⟩,⟨83089,209903936908893⟩,⟨83137,286583476436561⟩,⟨83177,293075928687008⟩,⟨83233,27517249297980⟩,⟨83257,317167194235321⟩,⟨83273,316980854391550⟩,⟨83401,357718829762458⟩,⟨83417,515373697778133⟩,⟨83449,250627521634080⟩,⟨83497,457920022110384⟩,⟨83537,558086066407921⟩,⟨83561,313942170876796⟩,⟨83609,581670495839770⟩,⟨83617,10983864664395⟩,⟨83641,266437066034667⟩,⟨83689,493344285390419⟩,⟨83737,71597738838863⟩,⟨83761,236378991293382⟩,⟨83777,74933572409942⟩,⟨83833,554519819316363⟩,⟨83857,551838947593056⟩,⟨83873,83481479801507⟩,⟨83921,176395088518681⟩]
private def fs:Array ℕ:=#[5,3,23,29,3,5,149,3,0,11,3,43,7,3,13,5,3,251,0,3,5,17,3,97,0,3,7,13,3,0,5,3,19,7,3,5,0,3,17,0,3,0,11,3,31,5,3,7,23,3,5,19,3,11,7,3,89,0,3,0,5,3,181,0,3,5,13,3,7,0,3,23,17,3,0,5,3,0,193,3,5,179,3,0,0,3,11,0,3,7,5,3,13,0,3,5,7,3,101,0,3,61,0,3,0,5,3,47,11,3,5,0,3,191,0,3,0,7,3,11,5,3,0,17,3,5,37,3]
private theorem table : ∀ i:Fin 128,let z:=8*(10368+i.val)+1;let w:=fs[i.val]!;z∈bucket82944w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose82944w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:82944≤z) (hi:z<83968) : ∃ A∈bucket82944w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10368,by omega⟩
  have eq : 8*(10368+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
