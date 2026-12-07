import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots13312 : List RootData := [⟨13313,22521031096⟩, ⟨13337,94249316266⟩, ⟨13417,2412344842178⟩, ⟨13441,1278177281203⟩, ⟨13457,2166929957825⟩, ⟨13513,401161077561⟩, ⟨13537,2192973922707⟩, ⟨13553,2042370258362⟩, ⟨13577,1039023744844⟩, ⟨13633,1062336033996⟩, ⟨13649,478041896438⟩, ⟨13681,2461592716536⟩, ⟨13697,1413860922649⟩, ⟨13721,1290159556624⟩, ⟨13729,935699288133⟩]
private def witness : Array ℕ := #[0,7,3,0,5,3,31,29,3,5,59,3,11,0,3,7,0,3,0,5,3,13,7,3,5,0,3,83,0,3,0,71,3,0,5,3,7,31,3,5,0,3,0,7,3,11,0,3,0,5,3,0,0,3,5,17,3,7,23,3,13,37,3,41]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1664+i.val)+1; let w:=witness[i.val]!; z∈roots13312.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup13312 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 13312≤z) (hi : z<13824) : ∃ A∈roots13312,A.p=z := by
  let i : Fin 64:=⟨z/8-1664,by omega⟩
  have eq : 8*(1664+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
