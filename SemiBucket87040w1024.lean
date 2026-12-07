import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket87040w1024:List RootData:=[⟨87041,583665307431097⟩,⟨87049,371896626147842⟩,⟨87121,326293123170032⟩,⟨87257,73791830318981⟩,⟨87281,204609239098671⟩,⟨87313,317697650830757⟩,⟨87337,226016452164044⟩,⟨87433,194194595445772⟩,⟨87473,366597050314877⟩,⟨87481,331787257296081⟩,⟨87553,174847384222149⟩,⟨87641,68073738519633⟩,⟨87649,508997812884405⟩,⟨87697,253560479724656⟩,⟨87721,543559400010165⟩,⟨87793,377304106195965⟩,⟨87833,217505703263486⟩,⟨87881,194833212401169⟩,⟨87961,634068776353846⟩,⟨87977,630225922247821⟩,⟨88001,650365960122337⟩]
private def fs:Array ℕ:=#[0,0,3,5,7,3,73,251,3,13,0,3,79,5,3,43,61,3,5,17,3,37,13,3,83,7,3,0,5,3,0,41,3,5,0,3,11,0,3,7,199,3,23,5,3,71,7,3,5,0,3,157,19,3,0,0,3,59,5,3,7,13,3,5,0,3,67,7,3,11,17,3,41,5,3,0,0,3,5,73,3,7,0,3,239,0,3,13,5,3,19,11,3,5,0,3,277,137,3,0,13,3,7,5,3,0,179,3,5,7,3,23,47,3,281,0,3,0,5,3,0,17,3,5,11,3,13,173]
private theorem table : ∀ i:Fin 128,let z:=8*(10880+i.val)+1;let w:=fs[i.val]!;z∈bucket87040w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose87040w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:87040≤z) (hi:z<88064) : ∃ A∈bucket87040w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10880,by omega⟩
  have eq : 8*(10880+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
