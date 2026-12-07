import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots18432 : List RootData := [⟨18433,6255284024053⟩, ⟨18457,1181141648216⟩, ⟨18481,3290670962766⟩, ⟨18521,4185101773135⟩, ⟨18553,237214639698⟩, ⟨18593,3101645678112⟩, ⟨18617,4625480984166⟩, ⟨18713,2147003136664⟩, ⟨18793,4571382998798⟩, ⟨18913,378987847603⟩]
private def witness : Array ℕ := #[0,3,19,0,3,7,0,3,53,5,3,0,7,3,5,0,3,31,13,3,0,11,3,0,5,3,7,17,3,5,71,3,11,7,3,0,97,3,41,5,3,73,137,3,5,0,3,7,31,3,37,83,3,109,5,3,79,13,3,5,0,3,23,29]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2304+i.val)+1; let w:=witness[i.val]!; z∈roots18432.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup18432 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 18432≤z) (hi : z<18944) : ∃ A∈roots18432,A.p=z := by
  let i : Fin 64:=⟨z/8-2304,by omega⟩
  have eq : 8*(2304+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
