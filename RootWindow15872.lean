import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots15872 : List RootData := [⟨15881,2138704187842⟩, ⟨15889,3770730158808⟩, ⟨15913,1362409670720⟩, ⟨15937,1951948879189⟩, ⟨16001,2298639038850⟩, ⟨16033,1455892161343⟩, ⟨16057,1881431960952⟩, ⟨16073,3658487897518⟩, ⟨16097,1057679912660⟩, ⟨16193,1858395324141⟩, ⟨16217,3427118649659⟩, ⟨16249,778117884277⟩, ⟨16273,42355736793⟩, ⟨16361,4170237949615⟩, ⟨16369,482756483969⟩]
private def witness : Array ℕ := #[3,0,0,3,5,0,3,17,0,3,7,11,3,13,5,3,0,7,3,5,0,3,11,0,3,0,13,3,0,5,3,7,127,3,5,29,3,19,7,3,0,17,3,0,5,3,109,0,3,5,0,3,7,43,3,11,19,3,17,5,3,0,0,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1984+i.val)+1; let w:=witness[i.val]!; z∈roots15872.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup15872 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 15872≤z) (hi : z<16384) : ∃ A∈roots15872,A.p=z := by
  let i : Fin 64:=⟨z/8-1984,by omega⟩
  have eq : 8*(1984+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
