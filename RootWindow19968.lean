import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots19968 : List RootData := [⟨19993,5488406171054⟩, ⟨20089,517605267889⟩, ⟨20113,4235962605786⟩, ⟨20129,5206207374208⟩, ⟨20161,249694645507⟩, ⟨20177,3774704398093⟩, ⟨20201,3403065634768⟩, ⟨20233,4821036333230⟩, ⟨20249,7379067306170⟩, ⟨20297,698084577496⟩, ⟨20353,7652289743833⟩, ⟨20369,8312670122437⟩, ⟨20393,3276116963996⟩, ⟨20441,98029101022⟩]
private def witness : Array ℕ := #[19,3,5,0,3,11,37,3,13,7,3,31,5,3,43,0,3,5,0,3,0,13,3,7,0,3,0,5,3,0,7,3,5,0,3,0,47,3,11,17,3,0,5,3,7,29,3,5,0,3,0,7,3,0,23,3,17,5,3,0,11,3,5,59]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2496+i.val)+1; let w:=witness[i.val]!; z∈roots19968.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup19968 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 19968≤z) (hi : z<20480) : ∃ A∈roots19968,A.p=z := by
  let i : Fin 64:=⟨z/8-2496,by omega⟩
  have eq : 8*(2496+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
