import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket66560w1024:List RootData:=[⟨66569,878486408454⟩,⟨66593,22689946065777⟩,⟨66601,259030792943166⟩,⟨66617,236820615578046⟩,⟨66697,83450806891972⟩,⟨66713,233491912763888⟩,⟨66721,106389372259651⟩,⟨66809,263634615685078⟩,⟨66841,181050045505434⟩,⟨66889,255000625325752⟩,⟨66977,195863433516547⟩,⟨67033,277983797098402⟩,⟨67049,222869602491223⟩,⟨67057,115769028894342⟩,⟨67073,71706000185000⟩,⟨67121,230383061617200⟩,⟨67129,254831577332164⟩,⟨67153,159029392789683⟩,⟨67169,193181395757516⟩,⟨67217,286621188436401⟩,⟨67273,66160122307736⟩,⟨67289,238685562168473⟩,⟨67369,168681969037387⟩,⟨67409,262881111248300⟩,⟨67433,179474092299821⟩,⟨67481,233515486247203⟩,⟨67489,306072669386866⟩,⟨67537,260341759053987⟩,⟨67577,152494478511554⟩]
private def fs:Array ℕ:=#[3,0,7,3,0,0,3,0,5,3,103,11,3,5,61,3,7,0,3,0,0,3,11,5,3,101,23,3,5,17,3,0,109,3,13,0,3,7,5,3,47,0,3,5,7,3,17,13,3,23,29,3,0,5,3,11,113,3,5,0,3,0,0,3,0,7,3,229,5,3,0,0,3,5,0,3,0,11,3,7,17,3,0,5,3,19,7,3,5,0,3,0,173,3,83,23,3,17,5,3,7,0,3,5,19,3,0,7,3,0,11,3,13,5,3,0,0,3,5,181,3,7,0,3,43,13,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(8320+i.val)+1;let w:=fs[i.val]!;z∈bucket66560w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose66560w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:66560≤z) (hi:z<67584) : ∃ A∈bucket66560w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8320,by omega⟩
  have eq : 8*(8320+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
