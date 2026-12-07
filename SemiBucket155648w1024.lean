import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket155648w1024:List RootData:=[⟨155657,3754085008175417⟩,⟨155689,2431780588772264⟩,⟨155777,93395611490243⟩,⟨155801,3132357719627451⟩,⟨155809,1196568600965307⟩,⟨155833,777779203659889⟩,⟨155849,3033741924887127⟩,⟨155921,1408124990110080⟩,⟨156041,763742063553505⟩,⟨156089,1839681288056820⟩,⟨156217,1536396966791756⟩,⟨156241,163569489207616⟩,⟨156257,3748754097684717⟩,⟨156329,1832680142616082⟩,⟨156353,3815724370552059⟩,⟨156361,833130888015226⟩,⟨156521,29747728972679⟩,⟨156577,97284235562257⟩,⟨156593,3206626647323629⟩,⟨156601,2647926431356235⟩,⟨156641,1562484899431590⟩]
private def fs:Array ℕ:=#[3,0,5,3,151,0,3,5,31,3,7,17,3,13,109,3,0,5,3,0,0,3,5,0,3,0,13,3,17,11,3,7,5,3,0,211,3,5,7,3,11,61,3,47,73,3,89,5,3,0,29,3,5,97,3,0,139,3,107,7,3,193,5,3,19,13,3,5,23,3,31,0,3,7,0,3,0,5,3,17,7,3,5,19,3,0,127,3,0,0,3,13,5,3,7,11,3,5,311,3,101,7,3,37,13,3,11,5,3,0,157,3,5,17,3,7,0,3,0,0,3,19,5,3,0,43,3,5]
private theorem table : ∀ i:Fin 128,let z:=8*(19456+i.val)+1;let w:=fs[i.val]!;z∈bucket155648w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose155648w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:155648≤z) (hi:z<156672) : ∃ A∈bucket155648w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19456,by omega⟩
  have eq : 8*(19456+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
