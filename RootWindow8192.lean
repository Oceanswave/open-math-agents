import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots8192 : List RootData := [⟨8209,406067943118⟩, ⟨8233,367621979731⟩, ⟨8273,137189146163⟩, ⟨8297,176204347054⟩, ⟨8329,486896762465⟩, ⟨8353,135100486274⟩, ⟨8369,78336708875⟩, ⟨8377,575236057718⟩, ⟨8513,74231384828⟩, ⟨8521,153448186703⟩, ⟨8537,406030294290⟩, ⟨8609,119281096065⟩, ⟨8641,445736270252⟩, ⟨8681,319272663296⟩, ⟨8689,587592967356⟩]
private def witness : Array ℕ := #[3,59,0,3,5,0,3,73,23,3,0,7,3,0,5,3,53,0,3,5,0,3,0,0,3,7,31,3,19,5,3,23,7,3,5,37,3,13,29,3,0,0,3,0,5,3,7,11,3,5,13,3,0,7,3,89,0,3,11,5,3,0,0,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1024+i.val)+1; let w:=witness[i.val]!; z∈roots8192.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup8192 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 8192≤z) (hi : z<8704) : ∃ A∈roots8192,A.p=z := by
  let i : Fin 64:=⟨z/8-1024,by omega⟩
  have eq : 8*(1024+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
