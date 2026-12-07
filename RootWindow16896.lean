import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots16896 : List RootData := [⟨16921,4575092912563⟩, ⟨16937,2825679704604⟩, ⟨16993,1653197279461⟩, ⟨17033,2793496083553⟩, ⟨17041,4348219973629⟩, ⟨17137,971384660326⟩, ⟨17209,2664219825594⟩, ⟨17257,4244598560668⟩, ⟨17321,2235571099610⟩, ⟨17377,1158747428626⟩, ⟨17393,495973788296⟩, ⟨17401,381967007090⟩]
private def witness : Array ℕ := #[61,3,13,0,3,0,5,3,7,71,3,5,0,3,73,7,3,0,0,3,37,5,3,19,23,3,5,109,3,7,0,3,17,131,3,89,5,3,103,0,3,5,19,3,47,0,3,23,11,3,7,5,3,0,13,3,5,7,3,11,0,3,0,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2112+i.val)+1; let w:=witness[i.val]!; z∈roots16896.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup16896 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 16896≤z) (hi : z<17408) : ∃ A∈roots16896,A.p=z := by
  let i : Fin 64:=⟨z/8-2112,by omega⟩
  have eq : 8*(2112+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
