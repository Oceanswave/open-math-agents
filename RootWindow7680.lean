import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots7680 : List RootData := [⟨7681,330757180067⟩, ⟨7753,111726028859⟩, ⟨7793,429843335438⟩, ⟨7817,133135132924⟩, ⟨7841,110766456168⟩, ⟨7873,334487210030⟩, ⟨7937,478722651832⟩, ⟨7993,49839873574⟩, ⟨8009,400403141358⟩, ⟨8017,307326145980⟩, ⟨8081,279498215048⟩, ⟨8089,323975231182⟩, ⟨8161,14023875170⟩]
private def witness : Array ℕ := #[0,3,43,5,3,7,59,3,5,0,3,17,7,3,0,29,3,0,5,3,0,47,3,5,0,3,7,53,3,41,89,3,0,5,3,19,13,3,5,0,3,0,0,3,29,11,3,7,5,3,0,0,3,5,7,3,11,79,3,31,0,3,13,5]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(960+i.val)+1; let w:=witness[i.val]!; z∈roots7680.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup7680 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 7680≤z) (hi : z<8192) : ∃ A∈roots7680,A.p=z := by
  let i : Fin 64:=⟨z/8-960,by omega⟩
  have eq : 8*(960+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
