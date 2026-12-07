import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket131072w1024:List RootData:=[⟨131113,627480956713724⟩,⟨131129,1493395791108795⟩,⟨131249,977900039460020⟩,⟨131297,152093786229157⟩,⟨131321,68399782527759⟩,⟨131441,2149598365020019⟩,⟨131449,1658614198626681⟩,⟨131489,794809229596323⟩,⟨131497,1682015838222530⟩,⟨131561,2142071621739229⟩,⟨131617,1001819662821217⟩,⟨131641,1513094816615784⟩,⟨131713,1128381888863026⟩,⟨131777,2250821064242520⟩,⟨131849,1835521172115801⟩,⟨131969,748821826173501⟩,⟨132001,404134883994481⟩,⟨132049,1576686420718069⟩]
private def fs:Array ℕ:=#[3,19,7,3,5,0,3,0,71,3,11,31,3,47,5,3,7,13,3,5,19,3,0,7,3,251,53,3,0,5,3,0,11,3,5,23,3,7,79,3,17,101,3,11,5,3,0,0,3,5,73,3,0,0,3,347,13,3,7,5,3,0,41,3,5,7,3,37,0,3,139,0,3,31,5,3,11,19,3,5,0,3,13,103,3,359,7,3,0,5,3,17,89,3,5,13,3,0,11,3,7,43,3,41,5,3,29,7,3,5,127,3,0,271,3,19,0,3,97,5,3,7,0,3,5,17,3,23]
private theorem table : ∀ i:Fin 128,let z:=8*(16384+i.val)+1;let w:=fs[i.val]!;z∈bucket131072w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose131072w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:131072≤z) (hi:z<132096) : ∃ A∈bucket131072w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16384,by omega⟩
  have eq : 8*(16384+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
