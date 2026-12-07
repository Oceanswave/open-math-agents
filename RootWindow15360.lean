import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots15360 : List RootData := [⟨15361,2871895661603⟩, ⟨15377,1504317861287⟩, ⟨15401,2119704324430⟩, ⟨15473,3181446318592⟩, ⟨15497,2111016289138⟩, ⟨15569,3380651092345⟩, ⟨15601,3731407709577⟩, ⟨15641,433811856570⟩, ⟨15649,359820165436⟩, ⟨15737,2736835628901⟩, ⟨15761,912490246578⟩, ⟨15809,2688620060029⟩, ⟨15817,657363419762⟩]
private def witness : Array ℕ := #[0,3,0,5,3,0,19,3,5,11,3,7,13,3,0,113,3,0,5,3,11,53,3,5,103,3,0,37,3,31,0,3,7,5,3,0,0,3,5,7,3,29,11,3,19,79,3,0,5,3,0,13,3,5,17,3,0,0,3,71,7,3,101,5]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1920+i.val)+1; let w:=witness[i.val]!; z∈roots15360.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup15360 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 15360≤z) (hi : z<15872) : ∃ A∈roots15360,A.p=z := by
  let i : Fin 64:=⟨z/8-1920,by omega⟩
  have eq : 8*(1920+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
