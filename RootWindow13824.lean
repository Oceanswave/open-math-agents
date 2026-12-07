import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots13824 : List RootData := [⟨13841,2016195300936⟩, ⟨13873,1760602759433⟩, ⟨13913,1203441112243⟩, ⟨13921,33719396479⟩, ⟨14009,1374044578460⟩, ⟨14033,2184252974957⟩, ⟨14057,290609245716⟩, ⟨14081,2485301096164⟩, ⟨14153,1344031199506⟩, ⟨14177,781834272571⟩, ⟨14249,1367685869147⟩, ⟨14281,1093869618163⟩, ⟨14321,1372518035816⟩]
private def witness : Array ℕ := #[5,3,0,11,3,5,0,3,17,13,3,0,0,3,7,5,3,23,61,3,5,7,3,0,107,3,0,19,3,0,5,3,0,73,3,5,11,3,71,67,3,0,7,3,0,5,3,11,13,3,5,43,3,0,53,3,7,0,3,17,5,3,0,7]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1728+i.val)+1; let w:=witness[i.val]!; z∈roots13824.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup13824 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 13824≤z) (hi : z<14336) : ∃ A∈roots13824,A.p=z := by
  let i : Fin 64:=⟨z/8-1728,by omega⟩
  have eq : 8*(1728+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
