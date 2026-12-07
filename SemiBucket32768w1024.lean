import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket32768w1024:List RootData:=[⟨32801,15281142763079⟩,⟨32833,24091934087317⟩,⟨32969,33717436942707⟩,⟨32993,21709405095094⟩,⟨33049,24082881465892⟩,⟨33073,28150436515927⟩,⟨33113,3366499739915⟩,⟨33161,27975910239931⟩,⟨33289,18960948082010⟩,⟨33329,22560605958970⟩,⟨33353,24067256964597⟩,⟨33377,33041355059779⟩,⟨33409,11218098570273⟩,⟨33457,17819995022886⟩,⟨33521,21812790275049⟩,⟨33529,18941367139218⟩,⟨33569,19248893919155⟩,⟨33577,26887093219287⟩,⟨33601,24545424802402⟩,⟨33617,36360435044439⟩,⟨33641,12506949731451⟩,⟨33713,10470767050112⟩,⟨33721,38137313129994⟩,⟨33769,32258792599802⟩]
private def fs:Array ℕ:=#[3,73,5,3,0,7,3,5,0,3,107,11,3,71,131,3,67,5,3,7,13,3,5,31,3,0,7,3,0,61,3,137,5,3,19,0,3,5,0,3,7,23,3,0,11,3,13,5,3,0,41,3,5,19,3,11,59,3,167,13,3,7,5,3,23,0,3,5,7,3,0,17,3,0,73,3,0,5,3,127,0,3,5,67,3,13,0,3,11,7,3,19,5,3,0,0,3,5,13,3,0,0,3,7,0,3,0,5,3,0,7,3,5,151,3,59,31,3,0,0,3,11,5,3,7,0,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(4096+i.val)+1;let w:=fs[i.val]!;z∈bucket32768w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose32768w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:32768≤z) (hi:z<33792) : ∃ A∈bucket32768w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-4096,by omega⟩
  have eq : 8*(4096+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
