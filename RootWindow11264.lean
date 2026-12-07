import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
def roots11264 : List RootData := [⟨11273,219163120046⟩, ⟨11321,1093094234637⟩, ⟨11329,352894428880⟩, ⟨11353,499013768684⟩, ⟨11369,227405204205⟩, ⟨11393,926536823020⟩, ⟨11489,918063739943⟩, ⟨11497,368482759998⟩, ⟨11593,358940254076⟩, ⟨11617,489062762132⟩, ⟨11633,1114175825845⟩, ⟨11657,151825673815⟩, ⟨11681,1079092688386⟩, ⟨11689,521600992714⟩]
private def witness : Array ℕ := #[3,0,29,3,11,5,3,0,0,3,5,0,3,0,31,3,0,13,3,7,5,3,17,107,3,5,7,3,0,0,3,29,41,3,83,5,3,11,23,3,5,0,3,13,0,3,0,7,3,0,5,3,0,0,3,5,13,3,37,11,3,7,19,3]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
private theorem lut : ∀ i : Fin 64, let z:=8*(1408+i.val)+1; let w:=witness[i.val]!; z∈roots11264.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z) := by decide +kernel
theorem lookup11264 {z : ℕ} (pr : z.Prime) (md : z%8=1) (lo : 11264≤z) (hi : z<11776) : ∃ A∈roots11264,A.p=z := by
  let i : Fin 64:=⟨z/8-1408,by omega⟩
  have eq : 8*(1408+i.val)+1=z:=by dsimp [i];omega
  have h:=lut i
  dsimp only at h
  rw [eq] at h
  rcases h with h|one|⟨lo,hi,dv⟩
  · exact List.mem_map.mp h
  · exact (pr.ne_one one).elim
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
