import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots12288 : List RootData := [⟨12289,1033022982822⟩, ⟨12329,1592943671299⟩, ⟨12377,792217039464⟩, ⟨12401,885228838345⟩, ⟨12409,5217785183⟩, ⟨12433,1252311763975⟩, ⟨12457,17667340137⟩, ⟨12473,393657337117⟩, ⟨12497,1176227323329⟩, ⟨12553,1764435882254⟩, ⟨12569,394174021889⟩, ⟨12577,615555756314⟩, ⟨12601,786514805193⟩, ⟨12641,880119325281⟩, ⟨12689,534987495106⟩, ⟨12697,97918111024⟩, ⟨12713,1615045601713⟩, ⟨12721,1671525178584⟩]
private def witness : Array ℕ := #[0,3,5,7,3,0,13,3,11,47,3,0,5,3,0,0,3,5,0,3,59,0,3,0,7,3,0,5,3,19,11,3,5,0,3,0,0,3,7,0,3,11,5,3,0,7,3,5,19,3,0,0,3,0,0,3,47,5,3,7,113,3,5,11]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1536+i.val)+1; let w:=witness[i.val]!; z∈roots12288.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup12288 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 12288≤z) (hi : z<12800) : ∃ A∈roots12288,A.p=z := by
  let i : Fin 64:=⟨z/8-1536,by omega⟩
  have eq : 8*(1536+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
