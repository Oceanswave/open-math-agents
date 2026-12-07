import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots14848 : List RootData := [⟨14897,2964651556611⟩, ⟨14929,161533028200⟩, ⟨14969,2440673673952⟩, ⟨15017,738474570195⟩, ⟨15073,2969414118429⟩, ⟨15121,751306920421⟩, ⟨15137,2309005158840⟩, ⟨15161,1920922600123⟩, ⟨15193,2269793729117⟩, ⟨15217,500576010870⟩, ⟨15233,2396353920890⟩, ⟨15241,3243036224168⟩, ⟨15289,2859303588389⟩, ⟨15313,3200545822958⟩, ⟨15329,529186298233⟩]
private def witness : Array ℕ := #[31,83,3,107,23,3,0,5,3,43,0,3,5,19,3,0,17,3,11,7,3,0,5,3,13,101,3,5,0,3,79,31,3,7,0,3,0,5,3,0,7,3,5,0,3,67,0,3,0,0,3,11,5,3,7,0,3,5,0,3,0,7,3,13]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1856+i.val)+1; let w:=witness[i.val]!; z∈roots14848.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup14848 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 14848≤z) (hi : z<15360) : ∃ A∈roots14848,A.p=z := by
  let i : Fin 64:=⟨z/8-1856,by omega⟩
  have eq : 8*(1856+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
