import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots6656 : List RootData := [⟨6673,243176074272⟩, ⟨6689,130125527801⟩, ⟨6737,61210535187⟩, ⟨6761,208153264805⟩, ⟨6793,41476557705⟩, ⟨6833,205113965196⟩, ⟨6841,190985967709⟩, ⟨6857,25510350213⟩, ⟨6961,313903511128⟩, ⟨6977,114654961844⟩, ⟨7001,197040236061⟩, ⟨7057,109071918459⟩, ⟨7121,150452056594⟩, ⟨7129,248185220415⟩]
private def witness : Array ℕ := #[3,5,0,3,0,37,3,7,11,3,0,5,3,0,7,3,5,0,3,11,17,3,0,0,3,0,5,3,7,83,3,5,31,3,13,7,3,17,0,3,0,5,3,0,43,3,5,13,3,7,0,3,11,73,3,47,5,3,0,0,3,5,23,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(832+i.val)+1; let w:=witness[i.val]!; z∈roots6656.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup6656 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 6656≤z) (hi : z<7168) : ∃ A∈roots6656,A.p=z := by
  let i : Fin 64:=⟨z/8-832,by omega⟩
  have eq : 8*(832+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
