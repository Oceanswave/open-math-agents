import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket25600w1024:List RootData:=[⟨25601,2184119219868⟩,⟨25609,6016585389529⟩,⟨25633,8416697138647⟩,⟨25657,4041232342183⟩,⟨25673,971952535164⟩,⟨25793,7527950653669⟩,⟨25801,6856632699712⟩,⟨25841,41531928761⟩,⟨25849,5787974226035⟩,⟨25873,13916861929605⟩,⟨25889,10429196410111⟩,⟨25913,1857308065950⟩,⟨25969,1797192497452⟩,⟨26017,13564296623800⟩,⟨26041,12636959489522⟩,⟨26113,15014209315233⟩,⟨26153,874441934666⟩,⟨26161,8769997490731⟩,⟨26177,14765079098741⟩,⟨26209,13381044090103⟩,⟨26249,2788609059454⟩,⟨26297,8488373072024⟩,⟨26321,4742723649369⟩,⟨26393,16242911116255⟩,⟨26417,17871683306157⟩,⟨26449,16541444856873⟩,⟨26489,223780117394⟩,⟨26497,5523319196861⟩,⟨26513,16204610046604⟩,⟨26561,13125117596030⟩]
private def fs:Array ℕ:=#[0,0,3,5,0,3,13,0,3,0,61,3,7,5,3,17,11,3,5,7,3,73,149,3,0,0,3,11,5,3,0,0,3,5,0,3,0,19,3,0,7,3,37,5,3,13,0,3,5,11,3,31,0,3,7,0,3,71,5,3,11,7,3,5,0,3,17,59,3,0,0,3,0,5,3,7,0,3,5,37,3,0,7,3,13,41,3,0,5,3,0,113,3,5,19,3,7,13,3,0,17,3,0,5,3,137,0,3,5,23,3,0,0,3,0,11,3,7,5,3,0,163,3,5,7,3,11,43]
private theorem table : ∀ i:Fin 128,let z:=8*(3200+i.val)+1;let w:=fs[i.val]!;z∈bucket25600w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose25600w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:25600≤z) (hi:z<26624) : ∃ A∈bucket25600w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3200,by omega⟩
  have eq : 8*(3200+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
