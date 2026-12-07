import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots5632 : List RootData := [⟨5641,133149093971⟩, ⟨5657,73698999393⟩, ⟨5689,156502627750⟩, ⟨5737,114121051886⟩, ⟨5801,55494248720⟩, ⟨5849,149741292136⟩, ⟨5857,21919236902⟩, ⟨5881,102399918292⟩, ⟨5897,102935648951⟩, ⟨5953,144726164019⟩, ⟨6073,77408552469⟩, ⟨6089,100989150325⟩, ⟨6113,29750626881⟩, ⟨6121,219488854206⟩]
private def witness : Array ℕ := #[43,0,3,0,5,3,13,0,3,5,29,3,17,0,3,11,7,3,53,5,3,0,37,3,5,19,3,0,0,3,7,0,3,0,5,3,31,7,3,5,0,3,47,43,3,13,17,3,11,5,3,7,23,3,5,0,3,0,7,3,0,0,3,17]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(704+i.val)+1; let w:=witness[i.val]!; z∈roots5632.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup5632 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 5632≤z) (hi : z<6144) : ∃ A∈roots5632,A.p=z := by
  let i : Fin 64:=⟨z/8-704,by omega⟩
  have eq : 8*(704+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
