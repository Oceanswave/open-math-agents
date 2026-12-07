import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots9216 : List RootData := [⟨9241,607286079291⟩, ⟨9257,353130058861⟩, ⟨9281,463409804227⟩, ⟨9337,298648947785⟩, ⟨9377,609824650737⟩, ⟨9433,27256130599⟩, ⟨9473,807282661048⟩, ⟨9497,807601377724⟩, ⟨9521,615657284804⟩, ⟨9601,269973789506⟩, ⟨9649,680649869161⟩, ⟨9689,894552792575⟩, ⟨9697,308583061921⟩, ⟨9721,184187253400⟩]
private def witness : Array ℕ := #[13,3,7,0,3,0,5,3,0,7,3,5,67,3,19,0,3,47,11,3,0,5,3,7,97,3,5,0,3,11,7,3,0,19,3,0,5,3,0,13,3,5,41,3,7,61,3,53,0,3,59,5,3,31,0,3,5,17,3,0,0,3,11,0]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1152+i.val)+1; let w:=witness[i.val]!; z∈roots9216.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup9216 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 9216≤z) (hi : z<9728) : ∃ A∈roots9216,A.p=z := by
  let i : Fin 64:=⟨z/8-1152,by omega⟩
  have eq : 8*(1152+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
