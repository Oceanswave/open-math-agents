import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots7168 : List RootData := [⟨7177,156801690284⟩, ⟨7193,50191583865⟩, ⟨7297,107445803507⟩, ⟨7321,245608480659⟩, ⟨7369,342975441861⟩, ⟨7393,224967247904⟩, ⟨7417,208316764245⟩, ⟨7433,171973760739⟩, ⟨7457,390941895859⟩, ⟨7481,15953419873⟩, ⟨7489,248368754048⟩, ⟨7529,202128224275⟩, ⟨7537,291271734689⟩, ⟨7561,202333504820⟩, ⟨7577,104440895752⟩, ⟨7649,82109105026⟩, ⟨7673,346330338914⟩]
private def witness : Array ℕ := #[67,0,3,0,19,3,7,5,3,13,11,3,5,7,3,37,0,3,71,0,3,11,5,3,17,0,3,5,0,3,31,0,3,0,7,3,0,5,3,0,0,3,5,11,3,0,0,3,7,0,3,0,5,3,11,7,3,5,17,3,0,13,3,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(896+i.val)+1; let w:=witness[i.val]!; z∈roots7168.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup7168 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 7168≤z) (hi : z<7680) : ∃ A∈roots7168,A.p=z := by
  let i : Fin 64:=⟨z/8-896,by omega⟩
  have eq : 8*(896+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
