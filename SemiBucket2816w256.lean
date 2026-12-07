import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket2816w256:List RootData:=[⟨2833,17013258988⟩,⟨2857,8625001090⟩,⟨2897,4464890484⟩,⟨2953,2195739525⟩,⟨2969,19755986728⟩,⟨3001,13705521274⟩,⟨3041,22455941969⟩,⟨3049,10392560232⟩]
private def fs:Array ℕ:=#[3,5,0,3,7,0,3,13,43,3,0,5,3,23,29,3,5,0,3,0,13,3,41,0,3,7,5,3,0,0,3,5]
private theorem table : ∀ i:Fin 32,let z:=8*(352+i.val)+1;let w:=fs[i.val]!;z∈bucket2816w256.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose2816w256 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:2816≤z) (hi:z<3072) : ∃ A∈bucket2816w256,A.p=z:=by
  let i:Fin 32:=⟨z/8-352,by omega⟩
  have eq : 8*(352+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
