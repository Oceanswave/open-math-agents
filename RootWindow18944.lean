import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots18944 : List RootData := [⟨19001,2070779319454⟩, ⟨19009,2822893653008⟩, ⟨19073,152783435500⟩, ⟨19081,6092389498488⟩, ⟨19121,4828674924949⟩, ⟨19249,4646336474913⟩, ⟨19273,7082803038392⟩, ⟨19289,168886173952⟩, ⟨19417,566473843882⟩, ⟨19433,5228601245192⟩, ⟨19441,1039970264912⟩]
private def witness : Array ℕ := #[3,11,67,3,7,5,3,0,0,3,5,7,3,43,17,3,0,0,3,13,5,3,0,11,3,5,107,3,29,127,3,17,7,3,11,5,3,71,0,3,5,0,3,0,23,3,7,139,3,61,5,3,19,7,3,5,11,3,13,0,3,0,0,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2368+i.val)+1; let w:=witness[i.val]!; z∈roots18944.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup18944 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 18944≤z) (hi : z<19456) : ∃ A∈roots18944,A.p=z := by
  let i : Fin 64:=⟨z/8-2368,by omega⟩
  have eq : 8*(2368+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
