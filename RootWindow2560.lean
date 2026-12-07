import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots2560 : List RootData := [⟨2593,10593375407⟩, ⟨2609,3800158763⟩, ⟨2617,3771621008⟩, ⟨2633,11849315345⟩, ⟨2657,13441307987⟩, ⟨2689,5111284121⟩, ⟨2713,2601240738⟩, ⟨2729,6062373478⟩, ⟨2753,14878787002⟩, ⟨2777,4479009191⟩, ⟨2801,6457882539⟩, ⟨2833,17013258988⟩, ⟨2857,8625001090⟩, ⟨2897,4464890484⟩, ⟨2953,2195739525⟩, ⟨2969,19755986728⟩, ⟨3001,13705521274⟩, ⟨3041,22455941969⟩, ⟨3049,10392560232⟩]
private def witness : Array ℕ := #[13,7,3,5,0,3,0,0,3,0,19,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,0,53,3,5,0,3,7,0,3,13,43,3,0,5,3,23,29,3,5,0,3,0,13,3,41,0,3,7,5,3,0,0,3,5]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(320+i.val)+1; let w:=witness[i.val]!; z∈roots2560.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup2560 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 2560≤z) (hi : z<3072) : ∃ A∈roots2560,A.p=z := by
  let i : Fin 64:=⟨z/8-320,by omega⟩
  have eq : 8*(320+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
