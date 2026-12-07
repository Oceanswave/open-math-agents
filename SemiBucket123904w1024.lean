import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket123904w1024:List RootData:=[⟨123953,173004710869680⟩,⟨124001,652456964207436⟩,⟨124097,1122259401750310⟩,⟨124121,275109207238197⟩,⟨124153,28179169096157⟩,⟨124193,297553100357828⟩,⟨124249,1632385131162635⟩,⟨124297,1620724600350468⟩,⟨124337,1427957827108629⟩,⟨124433,1046685855993779⟩,⟨124489,834297330776083⟩,⟨124513,453185122036542⟩,⟨124529,690592645999148⟩,⟨124561,999398674376163⟩,⟨124577,471697044002356⟩,⟨124601,969535611432330⟩,⟨124633,1041401194194167⟩,⟨124673,1088281927064227⟩,⟨124721,1675133022439150⟩,⟨124753,1672987615576106⟩,⟨124769,667412551425762⟩,⟨124777,236257617285338⟩,⟨124793,337189366669910⟩,⟨124897,684237528539332⟩]
private def fs:Array ℕ:=#[5,17,3,13,11,3,0,113,3,7,5,3,0,269,3,5,7,3,17,131,3,53,167,3,0,5,3,0,101,3,5,0,3,227,23,3,0,7,3,31,5,3,13,0,3,5,151,3,11,0,3,7,17,3,0,5,3,23,7,3,5,19,3,47,83,3,0,107,3,17,5,3,7,0,3,5,0,3,0,7,3,11,0,3,0,5,3,0,353,3,5,0,3,7,13,3,0,41,3,19,5,3,0,11,3,5,0,3,0,0,3,0,37,3,7,5,3,127,19,3,5,7,3,71,0,3,23,53]
private theorem table : ∀ i:Fin 128,let z:=8*(15488+i.val)+1;let w:=fs[i.val]!;z∈bucket123904w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose123904w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:123904≤z) (hi:z<124928) : ∃ A∈bucket123904w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15488,by omega⟩
  have eq : 8*(15488+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
