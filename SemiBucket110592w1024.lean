import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket110592w1024:List RootData:=[⟨110609,83999562196250⟩,⟨110641,757454435794350⟩,⟨110681,241169974220849⟩,⟨110729,1056364211944022⟩,⟨110753,898858451042470⟩,⟨110777,948017831999456⟩,⟨110849,214814332526174⟩,⟨110881,987468120141481⟩,⟨110921,146919465039749⟩,⟨110969,910734318768155⟩,⟨110977,467335003009342⟩,⟨111049,582754545193205⟩,⟨111121,575933390872372⟩,⟨111217,802515138980501⟩,⟨111337,536311476961361⟩,⟨111409,640972125229462⟩,⟨111497,1311890913042659⟩,⟨111521,356023859711248⟩,⟨111577,1117641272163377⟩,⟨111593,893297232675704⟩]
private def fs:Array ℕ:=#[7,3,0,13,3,317,0,3,239,5,3,0,71,3,5,19,3,0,11,3,0,7,3,0,5,3,179,29,3,5,137,3,0,17,3,7,0,3,43,5,3,0,7,3,5,181,3,0,0,3,17,11,3,19,5,3,7,0,3,5,31,3,11,7,3,23,0,3,13,5,3,89,19,3,5,251,3,7,0,3,41,13,3,71,5,3,257,109,3,5,157,3,163,0,3,11,193,3,7,5,3,17,0,3,5,7,3,13,227,3,19,23,3,0,5,3,0,11,3,5,13,3,31,0,3,0,7,3]
private theorem table : ∀ i:Fin 128,let z:=8*(13824+i.val)+1;let w:=fs[i.val]!;z∈bucket110592w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose110592w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:110592≤z) (hi:z<111616) : ∃ A∈bucket110592w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-13824,by omega⟩
  have eq : 8*(13824+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
