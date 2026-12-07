import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots20480 : List RootData := [⟨20521,1812497277973⟩, ⟨20593,5400416515912⟩, ⟨20641,6087139052168⟩, ⟨20681,2787627467095⟩, ⟨20753,2694543092902⟩, ⟨20809,1400706854405⟩, ⟨20849,5993299770616⟩, ⟨20857,2026417930784⟩, ⟨20873,4964572477667⟩, ⟨20897,7096944281523⟩, ⟨20921,1363051096028⟩, ⟨20929,9138154378760⟩]
private def witness : Array ℕ := #[3,7,103,3,73,0,3,11,5,3,29,67,3,5,0,3,37,53,3,47,0,3,7,5,3,0,17,3,5,7,3,19,89,3,0,13,3,79,5,3,11,0,3,5,83,3,0,0,3,0,7,3,0,5,3,0,0,3,5,23,3,13,11,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2560+i.val)+1; let w:=witness[i.val]!; z∈roots20480.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup20480 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 20480≤z) (hi : z<20992) : ∃ A∈roots20480,A.p=z := by
  let i : Fin 64:=⟨z/8-2560,by omega⟩
  have eq : 8*(2560+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
