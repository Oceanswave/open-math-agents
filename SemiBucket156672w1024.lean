import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket156672w1024:List RootData:=[⟨156817,478553337451415⟩,⟨156833,3614391032932412⟩,⟨156841,3295139428983835⟩,⟨156913,196464774533605⟩,⟨157049,2171743709258055⟩,⟨157057,908382051280588⟩,⟨157081,2371151507442142⟩,⟨157177,2385220550655193⟩,⟨157217,1673802075332257⟩,⟨157273,1250355196900623⟩,⟨157321,654058600691875⟩,⟨157393,1234730300576144⟩,⟨157433,2143418642622122⟩,⟨157457,815633599466156⟩,⟨157489,1069293148925568⟩,⟨157513,3505227152352566⟩,⟨157561,152216296043307⟩,⟨157649,2269338635957268⟩]
private def fs:Array ℕ:=#[11,3,13,71,3,67,53,3,7,5,3,11,19,3,5,7,3,233,0,3,0,0,3,227,5,3,59,151,3,5,0,3,23,11,3,31,7,3,29,5,3,13,197,3,5,373,3,0,0,3,7,0,3,17,5,3,47,7,3,5,41,3,73,0,3,191,11,3,0,5,3,7,67,3,5,0,3,11,7,3,13,0,3,43,5,3,37,17,3,5,0,3,7,13,3,0,29,3,0,5,3,23,0,3,5,0,3,19,263,3,11,0,3,7,5,3,359,397,3,5,7,3,0,37,3,29,19,3]
private theorem table : ∀ i:Fin 128,let z:=8*(19584+i.val)+1;let w:=fs[i.val]!;z∈bucket156672w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose156672w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:156672≤z) (hi:z<157696) : ∃ A∈bucket156672w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19584,by omega⟩
  have eq : 8*(19584+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
