import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket52224w1024:List RootData:=[⟨52249,120160470051243⟩,⟨52289,57981501636152⟩,⟨52313,67674869350948⟩,⟨52321,64079987388755⟩,⟨52361,106573244621119⟩,⟨52369,81680655074468⟩,⟨52433,28145391862373⟩,⟨52457,53034612477743⟩,⟨52489,59350108123188⟩,⟨52529,95473715933121⟩,⟨52553,43822756083287⟩,⟨52561,21389611078227⟩,⟨52609,58524125246238⟩,⟨52673,30035164986110⟩,⟨52697,56790738938145⟩,⟨52721,130608439016875⟩,⟨52769,145079099972738⟩,⟨52817,118839142098047⟩,⟨52889,38024892618260⟩,⟨52937,55804152868556⟩,⟨53017,146887760480371⟩,⟨53089,59070965549056⟩,⟨53113,5692966871612⟩,⟨53129,46840488918152⟩,⟨53161,122741153886476⟩,⟨53201,92390707119593⟩,⟨53233,102250684070938⟩]
private def fs:Array ℕ:=#[5,3,7,0,3,5,13,3,0,7,3,0,0,3,199,5,3,0,0,3,5,11,3,7,23,3,0,229,3,0,5,3,11,0,3,5,17,3,0,107,3,0,0,3,7,5,3,23,0,3,5,7,3,17,11,3,0,139,3,0,5,3,0,67,3,5,71,3,0,89,3,13,7,3,0,5,3,53,41,3,5,37,3,0,13,3,7,11,3,0,5,3,211,7,3,5,197,3,11,0,3,181,29,3,17,5,3,7,0,3,5,0,3,0,7,3,23,0,3,41,5,3,0,13,3,5,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(6528+i.val)+1;let w:=fs[i.val]!;z∈bucket52224w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose52224w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:52224≤z) (hi:z<53248) : ∃ A∈bucket52224w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-6528,by omega⟩
  have eq : 8*(6528+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
