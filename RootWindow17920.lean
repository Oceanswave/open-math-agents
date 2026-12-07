import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots17920 : List RootData := [⟨17921,2539065833004⟩, ⟨17929,4918449165444⟩, ⟨17977,1522607710864⟩, ⟨18041,2977824289059⟩, ⟨18049,574394974374⟩, ⟨18089,2052697178303⟩, ⟨18097,4114720283929⟩, ⟨18121,2443556801219⟩, ⟨18169,569250306278⟩, ⟨18217,5824672483802⟩, ⟨18233,3598989485137⟩, ⟨18257,4555016465780⟩, ⟨18289,1435193375117⟩, ⟨18313,2624827420074⟩, ⟨18329,5420842055745⟩, ⟨18353,1120126391606⟩, ⟨18401,1569772625868⟩]
private def witness : Array ℕ := #[0,0,3,5,13,3,7,0,3,19,47,3,43,5,3,0,0,3,5,11,3,0,0,3,59,0,3,7,5,3,11,0,3,5,7,3,131,0,3,0,17,3,0,5,3,101,0,3,5,0,3,0,11,3,0,7,3,17,5,3,0,41,3,5]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(2240+i.val)+1; let w:=witness[i.val]!; z∈roots17920.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup17920 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 17920≤z) (hi : z<18432) : ∃ A∈roots17920,A.p=z := by
  let i : Fin 64:=⟨z/8-2240,by omega⟩
  have eq : 8*(2240+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
