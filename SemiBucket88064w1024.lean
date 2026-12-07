import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket88064w1024:List RootData:=[⟨88129,663997664207907⟩,⟨88169,478371295288799⟩,⟨88177,396453502251432⟩,⟨88241,594235112657644⟩,⟨88289,409262987372552⟩,⟨88321,362471530346339⟩,⟨88337,405713198827444⟩,⟨88513,76093702653987⟩,⟨88609,276255862679196⟩,⟨88657,346652337941621⟩,⟨88681,211488156976404⟩,⟨88721,277512297966776⟩,⟨88729,683480101137926⟩,⟨88793,244083353436118⟩,⟨88801,339746850734932⟩,⟨88817,360911804720325⟩,⟨88873,260097029073931⟩,⟨88897,26622590737835⟩,⟨88937,101834736579128⟩,⟨88969,343365760261005⟩,⟨88993,142163827734562⟩,⟨89009,373633041357056⟩,⟨89017,98980104361917⟩,⟨89041,344390975467239⟩,⟨89057,451145056808805⟩]
private def fs:Array ℕ:=#[3,29,7,3,37,5,3,11,0,3,5,13,3,0,0,3,7,193,3,19,5,3,0,7,3,5,41,3,0,11,3,47,0,3,0,5,3,7,19,3,5,37,3,211,7,3,191,59,3,53,5,3,23,107,3,5,0,3,7,29,3,17,11,3,101,5,3,41,0,3,5,61,3,11,0,3,13,0,3,7,5,3,0,0,3,5,7,3,29,13,3,0,0,3,0,5,3,73,23,3,5,0,3,103,0,3,11,7,3,0,5,3,17,0,3,5,0,3,0,0,3,7,0,3,0,5,3,229]
private theorem table : ∀ i:Fin 128,let z:=8*(11008+i.val)+1;let w:=fs[i.val]!;z∈bucket88064w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose88064w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:88064≤z) (hi:z<89088) : ∃ A∈bucket88064w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11008,by omega⟩
  have eq : 8*(11008+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
