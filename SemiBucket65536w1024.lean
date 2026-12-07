import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket65536w1024:List RootData:=[⟨65537,11545425749632⟩,⟨65609,235366282089673⟩,⟨65617,1325371942205⟩,⟨65633,106474854155495⟩,⟨65657,144259894903173⟩,⟨65713,154549469351486⟩,⟨65729,163782808641459⟩,⟨65761,152053466309662⟩,⟨65777,102216418005278⟩,⟨65809,110337707649006⟩,⟨65881,217122984235292⟩,⟨65921,279406545442583⟩,⟨65929,70942328467662⟩,⟨65993,154705924515010⟩,⟨66041,135761358193727⟩,⟨66089,54115806901313⟩,⟨66137,254238874617474⟩,⟨66161,113925738688214⟩,⟨66169,103054330937511⟩,⟨66337,39590692939501⟩,⟨66361,228445408842089⟩,⟨66377,223639335454142⟩,⟨66449,197464111556682⟩,⟨66457,48982020631262⟩,⟨66529,32094628683010⟩,⟨66553,256786432107872⟩]
private def fs:Array ℕ:=#[0,5,3,53,7,3,5,11,3,0,0,3,0,41,3,0,5,3,7,13,3,5,0,3,0,7,3,47,0,3,0,5,3,29,0,3,5,43,3,7,11,3,19,0,3,13,5,3,0,0,3,5,101,3,41,17,3,0,13,3,7,5,3,0,257,3,5,7,3,0,157,3,17,11,3,0,5,3,0,0,3,5,37,3,11,23,3,107,7,3,59,5,3,79,151,3,5,13,3,19,0,3,7,0,3,0,5,3,23,7,3,5,31,3,0,0,3,11,19,3,29,5,3,7,0,3,5,0]
private theorem table : ∀ i:Fin 128,let z:=8*(8192+i.val)+1;let w:=fs[i.val]!;z∈bucket65536w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose65536w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:65536≤z) (hi:z<66560) : ∃ A∈bucket65536w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-8192,by omega⟩
  have eq : 8*(8192+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
