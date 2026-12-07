import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket138240w1024:List RootData:=[⟨138241,1561794907209216⟩,⟨138289,1452304957398526⟩,⟨138337,492621313778493⟩,⟨138401,1854534256227007⟩,⟨138433,893274959908167⟩,⟨138449,1604772951904314⟩,⟨138497,770339727714402⟩,⟨138569,1240755698868186⟩,⟨138577,27534864721801⟩,⟨138617,743538784837896⟩,⟨138641,1784453879530857⟩,⟨138793,1247966260811215⟩,⟨138841,1760650411943182⟩,⟨138889,2619099266511344⟩,⟨138937,316643263930536⟩,⟨138977,1075547774123914⟩,⟨139033,476108961079795⟩,⟨139121,2102286996712789⟩,⟨139169,2139763149843976⟩,⟨139177,976151811022628⟩,⟨139201,259270778475518⟩,⟨139241,70176269552864⟩]
private def fs:Array ℕ:=#[0,3,7,5,3,11,0,3,5,7,3,17,0,3,31,83,3,19,5,3,0,61,3,5,0,3,0,11,3,59,7,3,0,5,3,71,19,3,5,349,3,0,0,3,7,17,3,0,5,3,0,7,3,5,101,3,331,13,3,23,11,3,17,5,3,7,151,3,5,0,3,11,7,3,19,0,3,191,5,3,29,0,3,5,53,3,7,0,3,283,79,3,0,5,3,97,13,3,5,0,3,211,241,3,11,23,3,7,5,3,0,373,3,5,7,3,0,0,3,109,0,3,13,5,3,0,11,3]
private theorem table : ∀ i:Fin 128,let z:=8*(17280+i.val)+1;let w:=fs[i.val]!;z∈bucket138240w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose138240w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:138240≤z) (hi:z<139264) : ∃ A∈bucket138240w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17280,by omega⟩
  have eq : 8*(17280+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
