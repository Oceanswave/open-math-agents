import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket49152w1024:List RootData:=[⟨49169,78804481994320⟩,⟨49177,115959665011577⟩,⟨49193,52622321036506⟩,⟨49201,12663253907793⟩,⟨49297,22285217098277⟩,⟨49369,80887668376396⟩,⟨49393,75999945453928⟩,⟨49409,60710704984704⟩,⟨49417,108965658943022⟩,⟨49433,102033308655613⟩,⟨49481,39648502369475⟩,⟨49529,69634585281050⟩,⟨49537,89803186733672⟩,⟨49633,36483487346221⟩,⟨49681,72758714681220⟩,⟨49697,228023308018⟩,⟨49801,71921664702565⟩,⟨49921,67049374596541⟩,⟨49937,106789779571776⟩,⟨49993,48370698996409⟩,⟨50033,33098087318150⟩,⟨50129,54248986528373⟩,⟨50153,25442107807588⟩]
private def fs:Array ℕ:=#[13,3,0,0,3,0,0,3,7,5,3,41,17,3,5,7,3,23,0,3,11,31,3,103,5,3,13,0,3,5,0,3,0,0,3,0,7,3,19,5,3,0,11,3,5,67,3,0,0,3,7,29,3,11,5,3,193,7,3,5,0,3,131,17,3,13,0,3,0,5,3,7,223,3,5,11,3,157,7,3,17,0,3,31,5,3,11,79,3,5,53,3,7,41,3,19,0,3,0,5,3,47,107,3,5,0,3,43,11,3,0,163,3,7,5,3,61,13,3,5,7,3,0,181,3,0,103,3]
private theorem table : ∀ i:Fin 128,let z:=8*(6144+i.val)+1;let w:=fs[i.val]!;z∈bucket49152w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose49152w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:49152≤z) (hi:z<50176) : ∃ A∈bucket49152w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6144,by omega⟩
  have eq : 8*(6144+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
