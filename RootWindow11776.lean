import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots11776 : List RootData := [⟨11777,1071421273227⟩, ⟨11801,975446411812⟩, ⟨11833,1625103649779⟩, ⟨11897,949662489917⟩, ⟨11953,549996061324⟩, ⟨11969,264664779867⟩, ⟨12041,320114731029⟩, ⟨12049,539569394459⟩, ⟨12073,1378948122284⟩, ⟨12097,1696470584683⟩, ⟨12113,63466825984⟩, ⟨12161,1498983566266⟩, ⟨12241,1056597330277⟩, ⟨12281,1560486508947⟩]
private def witness : Array ℕ := #[0,5,3,0,7,3,5,0,3,17,71,3,31,109,3,0,5,3,7,79,3,5,0,3,0,7,3,67,11,3,61,5,3,0,0,3,5,0,3,7,0,3,0,17,3,53,5,3,0,43,3,5,89,3,29,19,3,13,0,3,7,5,3,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1472+i.val)+1; let w:=witness[i.val]!; z∈roots11776.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup11776 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 11776≤z) (hi : z<12288) : ∃ A∈roots11776,A.p=z := by
  let i : Fin 64:=⟨z/8-1472,by omega⟩
  have eq : 8*(1472+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
