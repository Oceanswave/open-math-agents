import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots8704 : List RootData := [⟨8713,564628563794⟩, ⟨8737,662045392546⟩, ⟨8753,358122803520⟩, ⟨8761,530944312943⟩, ⟨8849,212527755724⟩, ⟨8929,295626989542⟩, ⟨8969,156012329433⟩, ⟨9001,239964808408⟩, ⟨9041,575752701908⟩, ⟨9049,611585009646⟩, ⟨9137,608392444991⟩, ⟨9161,702329370939⟩, ⟨9209,247538487576⟩]
private def witness : Array ℕ := #[5,0,3,7,0,3,0,0,3,67,5,3,13,23,3,5,11,3,0,17,3,19,83,3,7,5,3,11,0,3,5,7,3,0,47,3,17,0,3,71,5,3,0,0,3,5,43,3,61,11,3,13,7,3,0,5,3,0,53,3,5,29,3,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1088+i.val)+1; let w:=witness[i.val]!; z∈roots8704.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup8704 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 8704≤z) (hi : z<9216) : ∃ A∈roots8704,A.p=z := by
  let i : Fin 64:=⟨z/8-1088,by omega⟩
  have eq : 8*(1088+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
