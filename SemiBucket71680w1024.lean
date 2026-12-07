import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket71680w1024:List RootData:=[⟨71713,325466487744404⟩,⟨71761,157447580351077⟩,⟨71777,79539465229945⟩,⟨71809,145540423068850⟩,⟨71849,293605473760250⟩,⟨71881,136105848751765⟩,⟨71993,4192881123031⟩,⟨72073,36211818845586⟩,⟨72089,231431652399881⟩,⟨72161,107161722083714⟩,⟨72169,96562098877646⟩,⟨72313,332521889329214⟩,⟨72337,235751283557573⟩,⟨72353,175371453552343⟩,⟨72481,4650003380116⟩,⟨72497,90048973893651⟩,⟨72577,324523674655005⟩,⟨72617,325843522373020⟩,⟨72649,27854668300581⟩,⟨72673,208761959880281⟩,⟨72689,96305947288112⟩]
private def fs:Array ℕ:=#[43,17,3,5,0,3,7,23,3,11,0,3,0,5,3,19,0,3,5,29,3,0,181,3,41,0,3,7,5,3,23,11,3,5,7,3,79,167,3,0,89,3,11,5,3,61,109,3,5,0,3,0,17,3,37,7,3,13,5,3,0,0,3,5,11,3,163,257,3,7,13,3,19,5,3,11,7,3,5,0,3,151,0,3,0,269,3,157,5,3,7,19,3,5,113,3,13,7,3,23,0,3,0,5,3,47,29,3,5,13,3,7,0,3,229,79,3,0,5,3,17,0,3,5,0,3,0,139]
private theorem table : ∀ i:Fin 128,let z:=8*(8960+i.val)+1;let w:=fs[i.val]!;z∈bucket71680w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose71680w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:71680≤z) (hi:z<72704) : ∃ A∈bucket71680w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8960,by omega⟩
  have eq : 8*(8960+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
