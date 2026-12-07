import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket22528w1024:List RootData:=[⟨22697,2134679808900⟩,⟨22721,6249991700712⟩,⟨22769,4445929631904⟩,⟨22777,4358525227482⟩,⟨22817,11306680676553⟩,⟨22921,5867941623590⟩,⟨22937,7510397893074⟩,⟨22961,3611669969358⟩,⟨22993,8225421482480⟩,⟨23017,6239724852352⟩,⟨23041,6867740646431⟩,⟨23057,4001665774510⟩,⟨23081,7731023438122⟩,⟨23201,2219197314354⟩,⟨23209,3691931408030⟩,⟨23297,11846187228266⟩,⟨23321,10169049469897⟩,⟨23369,7345021877925⟩,⟨23417,9139398933617⟩,⟨23473,8155454472980⟩,⟨23497,12339082147267⟩,⟨23537,2448684659640⟩]
private def fs:Array ℕ:=#[13,31,3,19,7,3,107,5,3,97,23,3,5,13,3,11,139,3,7,37,3,0,5,3,0,7,3,5,61,3,0,0,3,23,151,3,0,5,3,7,73,3,5,89,3,47,7,3,11,0,3,0,5,3,0,103,3,5,0,3,7,0,3,31,0,3,0,5,3,0,11,3,5,29,3,101,17,3,13,19,3,7,5,3,0,0,3,5,7,3,67,13,3,17,31,3,0,5,3,0,41,3,5,11,3,0,97,3,149,7,3,0,5,3,11,131,3,5,0,3,83,0,3,7,43,3,0,5]
private theorem table : ∀ i:Fin 128,let z:=8*(2816+i.val)+1;let w:=fs[i.val]!;z∈bucket22528w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose22528w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:22528≤z) (hi:z<23552) : ∃ A∈bucket22528w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-2816,by omega⟩
  have eq : 8*(2816+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
