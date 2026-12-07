import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots10240 : List RootData := [⟨10273,517940011478⟩, ⟨10289,300780182131⟩, ⟨10313,536493810519⟩, ⟨10321,833539251179⟩, ⟨10337,288129442022⟩, ⟨10369,366960416631⟩, ⟨10433,437772878749⟩, ⟨10457,304268563425⟩, ⟨10513,140547607926⟩, ⟨10529,896162503294⟩, ⟨10601,1009344889742⟩, ⟨10657,119480349382⟩, ⟨10729,625458316131⟩]
private def witness : Array ℕ := #[7,37,3,5,0,3,0,7,3,0,0,3,0,5,3,13,0,3,5,19,3,7,11,3,0,53,3,0,5,3,47,17,3,5,0,3,0,41,3,61,59,3,7,5,3,0,103,3,5,7,3,23,0,3,13,11,3,19,5,3,71,0,3,5]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1280+i.val)+1; let w:=witness[i.val]!; z∈roots10240.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup10240 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 10240≤z) (hi : z<10752) : ∃ A∈roots10240,A.p=z := by
  let i : Fin 64:=⟨z/8-1280,by omega⟩
  have eq : 8*(1280+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
