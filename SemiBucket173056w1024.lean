import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket173056w1024:List RootData:=[⟨173081,1587527785431449⟩,⟨173137,1001590974424257⟩,⟨173177,563425099686393⟩,⟨173209,3215208157064713⟩,⟨173249,2585175700378484⟩,⟨173273,4184678255687306⟩,⟨173297,941824928725321⟩,⟨173473,1600888377192426⟩,⟨173497,4406864834192084⟩,⟨173561,2333129416137700⟩,⟨173617,784264863061190⟩,⟨173713,3967142387706983⟩,⟨173729,4305935944142647⟩,⟨173777,408527148544662⟩,⟨173897,376788689814785⟩,⟨173969,3887415763774212⟩,⟨173977,4856604766746165⟩,⟨173993,3336193589916868⟩,⟨174017,216905903479074⟩,⟨174049,827015945838⟩]
private def fs:Array ℕ:=#[61,5,3,0,7,3,5,331,3,11,0,3,347,43,3,0,5,3,7,0,3,5,107,3,0,7,3,0,17,3,0,5,3,31,13,3,5,229,3,7,281,3,11,59,3,17,5,3,251,29,3,5,0,3,19,0,3,167,73,3,7,5,3,0,11,3,5,7,3,127,0,3,401,13,3,11,5,3,29,17,3,5,0,3,0,71,3,239,7,3,0,5,3,151,179,3,5,11,3,13,23,3,7,41,3,0,5,3,11,7,3,5,13,3,0,0,3,0,191,3,0,5,3,7,0,3,5,109]
private theorem table : ∀ i:Fin 128,let z:=8*(21632+i.val)+1;let w:=fs[i.val]!;z∈bucket173056w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose173056w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:173056≤z) (hi:z<174080) : ∃ A∈bucket173056w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-21632,by omega⟩
  have eq : 8*(21632+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
