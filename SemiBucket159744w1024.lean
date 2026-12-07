import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket159744w1024:List RootData:=[⟨159769,1697282060579993⟩,⟨159793,1794288937710100⟩,⟨159833,2200544687964300⟩,⟨159857,2341866145189704⟩,⟨159937,2836026151850532⟩,⟨159977,2061644348498382⟩,⟨160001,3961674160460751⟩,⟨160009,3866546709389505⟩,⟨160033,2241280214898636⟩,⟨160049,1939118982481593⟩,⟨160073,3247558558235865⟩,⟨160081,3815263136874256⟩,⟨160169,1872700362686056⟩,⟨160201,2813441802459107⟩,⟨160217,732660813281284⟩,⟨160313,2906056828767204⟩,⟨160409,2470320376824547⟩,⟨160441,1753540052576011⟩,⟨160481,3867135255533928⟩,⟨160553,1059395200636399⟩,⟨160649,3424499789770798⟩,⟨160681,205091517167278⟩,⟨160697,4051473988511251⟩,⟨160753,593895594582390⟩]
private def fs:Array ℕ:=#[5,3,7,0,3,5,0,3,13,7,3,0,11,3,0,5,3,61,281,3,5,13,3,7,0,3,17,19,3,0,5,3,0,0,3,5,0,3,0,23,3,0,0,3,7,5,3,13,47,3,5,7,3,0,31,3,11,0,3,0,5,3,23,191,3,5,83,3,89,157,3,0,7,3,223,5,3,17,11,3,5,107,3,0,19,3,7,0,3,11,5,3,0,7,3,5,151,3,229,13,3,0,307,3,103,5,3,7,23,3,5,11,3,0,7,3,31,0,3,0,5,3,11,97,3,5,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(19968+i.val)+1;let w:=fs[i.val]!;z∈bucket159744w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose159744w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:159744≤z) (hi:z<160768) : ∃ A∈bucket159744w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19968,by omega⟩
  have eq : 8*(19968+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
