import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket86016w1024:List RootData:=[⟨86017,438541302474895⟩,⟨86113,205183233862426⟩,⟨86137,590912910180125⟩,⟨86161,485081833220273⟩,⟨86201,114195740992197⟩,⟨86209,554252829521594⟩,⟨86249,477863045145596⟩,⟨86257,507028825436276⟩,⟨86297,109046233487363⟩,⟨86353,145007390272981⟩,⟨86369,177105924562437⟩,⟨86441,317119137752561⟩,⟨86561,220357472987368⟩,⟨86689,412135437567908⟩,⟨86729,348514180178050⟩,⟨86753,121632539083123⟩,⟨86857,613025222504692⟩,⟨86929,652195956250436⟩,⟨86969,618087784397828⟩,⟨86993,401980164945877⟩]
private def fs:Array ℕ:=#[0,3,227,139,3,47,5,3,59,19,3,5,0,3,43,0,3,101,0,3,7,5,3,0,0,3,5,7,3,0,0,3,11,13,3,0,5,3,37,131,3,5,0,3,0,17,3,19,7,3,103,5,3,0,11,3,5,43,3,13,67,3,7,31,3,11,5,3,0,7,3,5,13,3,257,37,3,41,23,3,193,5,3,7,0,3,5,11,3,0,7,3,0,53,3,107,5,3,11,47,3,5,71,3,7,0,3,109,283,3,113,5,3,17,0,3,5,89,3,0,11,3,0,19,3,7,5,3]
private theorem table : ∀ i:Fin 128,let z:=8*(10752+i.val)+1;let w:=fs[i.val]!;z∈bucket86016w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose86016w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:86016≤z) (hi:z<87040) : ∃ A∈bucket86016w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-10752,by omega⟩
  have eq : 8*(10752+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
