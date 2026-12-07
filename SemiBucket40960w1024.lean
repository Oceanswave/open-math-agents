import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket40960w1024:List RootData:=[⟨40961,41596663591390⟩,⟨40993,42604903915376⟩,⟨41017,24773666169040⟩,⟨41057,10866756020259⟩,⟨41081,64395007388209⟩,⟨41113,17568492015262⟩,⟨41161,38766215952925⟩,⟨41177,7306309573491⟩,⟨41201,17984072078185⟩,⟨41233,47960521376562⟩,⟨41257,54321649121451⟩,⟨41281,52344456226577⟩,⟨41513,3528500973718⟩,⟨41521,35738421777628⟩,⟨41593,63164136571203⟩,⟨41609,50640115598870⟩,⟨41617,551761302094⟩,⟨41641,37339406735413⟩,⟨41681,36745666738912⟩,⟨41729,2886657847252⟩,⟨41737,66898610207726⟩,⟨41761,63745126299217⟩,⟨41777,41794224324517⟩,⟨41801,66706421556840⟩,⟨41809,11838090561156⟩,⟨41849,31543617264779⟩,⟨41897,13807956796723⟩,⟨41953,71507919933736⟩,⟨41969,3697087748105⟩]
private def fs:Array ℕ:=#[0,53,3,5,0,3,23,0,3,37,7,3,0,5,3,0,17,3,5,0,3,11,31,3,7,0,3,0,5,3,0,7,3,5,0,3,13,0,3,149,0,3,61,5,3,7,37,3,5,13,3,41,7,3,11,19,3,83,5,3,29,181,3,5,67,3,7,17,3,0,0,3,73,5,3,13,11,3,5,0,3,0,0,3,17,0,3,7,5,3,0,47,3,5,7,3,0,0,3,43,0,3,0,5,3,0,0,3,5,11,3,0,19,3,13,7,3,0,5,3,11,23,3,5,0,3,0,13]
private theorem table : ∀ i:Fin 128,let z:=8*(5120+i.val)+1;let w:=fs[i.val]!;z∈bucket40960w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose40960w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:40960≤z) (hi:z<41984) : ∃ A∈bucket40960w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5120,by omega⟩
  have eq : 8*(5120+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
