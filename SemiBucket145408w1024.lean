import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket145408w1024:List RootData:=[⟨145417,1700625819795347⟩,⟨145433,672671364348851⟩,⟨145441,526681211407311⟩,⟨145513,1470348833100827⟩,⟨145577,1611740679716937⟩,⟨145601,135904725745993⟩,⟨145633,3070557327768666⟩,⟨145681,2706604035867567⟩,⟨145721,780654147477602⟩,⟨145753,153239213361445⟩,⟨145777,2368399927158302⟩,⟨145897,285096077915856⟩,⟨145969,2619719641679679⟩,⟨146009,1330982846446513⟩,⟨146033,2712278457946384⟩,⟨146057,1208875906911694⟩,⟨146161,709501504960286⟩,⟨146249,199396766174805⟩,⟨146273,2201514260204442⟩,⟨146297,1490841935809571⟩,⟨146369,1998629614343213⟩,⟨146417,2036672759858580⟩]
private def fs:Array ℕ:=#[11,0,3,0,0,3,13,5,3,7,73,3,5,0,3,269,7,3,59,13,3,0,5,3,0,29,3,5,0,3,7,113,3,11,0,3,53,5,3,0,61,3,5,0,3,13,0,3,31,211,3,7,5,3,29,11,3,5,7,3,23,0,3,79,337,3,11,5,3,227,0,3,5,67,3,0,151,3,0,7,3,0,5,3,13,139,3,5,11,3,19,317,3,7,0,3,127,5,3,11,7,3,5,257,3,0,23,3,0,19,3,0,5,3,7,41,3,5,17,3,0,7,3,13,281,3,0,5]
private theorem table : ∀ i:Fin 128,let z:=8*(18176+i.val)+1;let w:=fs[i.val]!;z∈bucket145408w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose145408w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:145408≤z) (hi:z<146432) : ∃ A∈bucket145408w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18176,by omega⟩
  have eq : 8*(18176+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
