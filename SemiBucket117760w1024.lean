import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket117760w1024:List RootData:=[⟨117809,1205458290965862⟩,⟨117833,147147789185846⟩,⟨117841,1468530743929987⟩,⟨117881,429443633852120⟩,⟨117889,1558607417732632⟩,⟨117937,266380609019681⟩,⟨117977,744749227674166⟩,⟨118033,950339190783677⟩,⟨118057,1067178886073516⟩,⟨118081,766869474124607⟩,⟨118169,778217563943082⟩,⟨118249,824410038617786⟩,⟨118273,1437090382670545⟩,⟨118297,1409362856750394⟩,⟨118361,25129682117978⟩,⟨118369,322722838616510⟩,⟨118409,680277217898776⟩,⟨118457,776689614275474⟩,⟨118529,1247597849121584⟩,⟨118633,982254138511262⟩,⟨118673,1118333111509197⟩,⟨118681,415562500942872⟩]
private def fs:Array ℕ:=#[7,29,3,5,13,3,0,7,3,0,0,3,19,5,3,0,0,3,5,61,3,7,0,3,11,179,3,0,5,3,13,19,3,5,0,3,97,0,3,71,0,3,7,5,3,41,11,3,5,7,3,0,59,3,181,17,3,11,5,3,317,0,3,5,0,3,23,0,3,13,7,3,17,5,3,0,0,3,5,11,3,0,13,3,7,83,3,0,5,3,11,7,3,5,31,3,0,113,3,103,53,3,283,5,3,7,17,3,5,0,3,59,7,3,0,0,3,29,5,3,227,13,3,5,149,3,7,41]
private theorem table : ∀ i:Fin 128,let z:=8*(14720+i.val)+1;let w:=fs[i.val]!;z∈bucket117760w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose117760w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:117760≤z) (hi:z<118784) : ∃ A∈bucket117760w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14720,by omega⟩
  have eq : 8*(14720+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
