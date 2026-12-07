import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket62464w1024:List RootData:=[⟨62473,112808609080849⟩,⟨62497,118887814503800⟩,⟨62617,60753197462826⟩,⟨62633,99809833500963⟩,⟨62753,64517492319749⟩,⟨62761,104852249135572⟩,⟨62801,224676938536340⟩,⟨62873,111861037805843⟩,⟨62897,230500529854905⟩,⟨62921,248997880074562⟩,⟨62929,149488581978606⟩,⟨62969,67449732205931⟩,⟨63073,73695046352381⟩,⟨63097,27693018434777⟩,⟨63113,193275012010804⟩,⟨63241,4617731138136⟩,⟨63281,180132842063267⟩,⟨63313,55638207343795⟩,⟨63337,74444644894109⟩,⟨63353,102265723849573⟩,⟨63361,208105637621751⟩,⟨63377,161804287529111⟩,⟨63409,187930712982157⟩,⟨63473,160239567480126⟩]
private def fs:Array ℕ:=#[5,0,3,7,0,3,11,103,3,23,5,3,73,13,3,5,53,3,137,0,3,0,37,3,7,5,3,19,11,3,5,7,3,149,43,3,0,0,3,11,5,3,0,107,3,5,19,3,17,239,3,0,7,3,0,5,3,0,0,3,5,11,3,0,71,3,7,251,3,29,5,3,11,7,3,5,0,3,13,0,3,0,17,3,19,5,3,7,181,3,5,13,3,31,7,3,37,0,3,17,5,3,0,19,3,5,0,3,7,0,3,0,0,3,0,5,3,13,0,3,5,229,3,67,23,3,0,11]
private theorem table : ∀ i:Fin 128,let z:=8*(7808+i.val)+1;let w:=fs[i.val]!;z∈bucket62464w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose62464w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:62464≤z) (hi:z<63488) : ∃ A∈bucket62464w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-7808,by omega⟩
  have eq : 8*(7808+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
