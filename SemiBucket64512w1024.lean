import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket64512w1024:List RootData:=[⟨64513,24216286054008⟩,⟨64553,43535161741194⟩,⟨64577,204839543403565⟩,⟨64601,92030657345792⟩,⟨64609,246828448587289⟩,⟨64633,213471448112234⟩,⟨64793,71257308871340⟩,⟨64817,26600201068705⟩,⟨64849,8325782956800⟩,⟨64921,233062685309010⟩,⟨64937,271470107774212⟩,⟨64969,261823018411781⟩,⟨65033,264886540838924⟩,⟨65089,185547003840150⟩,⟨65129,7723291804040⟩,⟨65257,200248484297260⟩,⟨65353,133508641690452⟩,⟨65393,235620083045582⟩,⟨65449,82553288217163⟩,⟨65497,128447674477245⟩,⟨65521,185997800528634⟩]
private def fs:Array ℕ:=#[0,3,173,11,3,0,7,3,0,5,3,0,0,3,5,0,3,13,19,3,7,71,3,31,5,3,61,7,3,5,13,3,239,211,3,0,11,3,0,5,3,7,0,3,5,29,3,11,7,3,139,0,3,0,5,3,13,0,3,5,103,3,7,79,3,0,193,3,67,5,3,151,0,3,5,19,3,0,53,3,11,17,3,7,5,3,113,61,3,5,7,3,71,0,3,13,97,3,17,5,3,83,11,3,5,0,3,131,13,3,0,7,3,11,5,3,31,0,3,5,233,3,43,0,3,7,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(8064+i.val)+1;let w:=fs[i.val]!;z∈bucket64512w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose64512w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:64512≤z) (hi:z<65536) : ∃ A∈bucket64512w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8064,by omega⟩
  have eq : 8*(8064+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
