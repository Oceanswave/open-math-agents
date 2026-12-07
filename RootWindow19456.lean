import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots19456 : List RootData := [⟨19457,2162793439606⟩, ⟨19489,4907530553702⟩, ⟨19553,5741848212716⟩, ⟨19577,2893634050452⟩, ⟨19609,653775033418⟩, ⟨19681,7502349603695⟩, ⟨19697,6430019518451⟩, ⟨19753,4487295169788⟩, ⟨19777,4810129211833⟩, ⟨19793,4460603463936⟩, ⟨19801,3181398580387⟩, ⟨19841,3947324238148⟩, ⟨19889,930334346611⟩, ⟨19913,2689685816010⟩, ⟨19937,7844909037119⟩, ⟨19961,5916523756726⟩]
private def witness : Array ℕ := #[0,5,3,7,0,3,5,13,3,59,7,3,0,31,3,0,5,3,17,0,3,5,29,3,7,11,3,103,0,3,0,5,3,13,109,3,5,0,3,53,0,3,0,0,3,7,5,3,0,23,3,5,7,3,0,101,3,0,11,3,0,5,3,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2432+i.val)+1; let w:=witness[i.val]!; z∈roots19456.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup19456 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 19456≤z) (hi : z<19968) : ∃ A∈roots19456,A.p=z := by
  let i : Fin 64:=⟨z/8-2432,by omega⟩
  have eq : 8*(2432+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
