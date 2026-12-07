import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket157696w1024:List RootData:=[⟨157721,2137531118942447⟩,⟨157769,2786907117413740⟩,⟨157793,1572183144154578⟩,⟨157841,2042060517160972⟩,⟨157889,2687626766195228⟩,⟨157897,1008948094720163⟩,⟨158009,2994210054522443⟩,⟨158017,3201264996079343⟩,⟨158113,1587972065922573⟩,⟨158129,1880642541117927⟩,⟨158161,1481197432782058⟩,⟨158201,3594449749750550⟩,⟨158209,3282354703736361⟩,⟨158233,3690296630780997⟩,⟨158329,2553225575261969⟩,⟨158393,452644538351978⟩,⟨158449,810362832880722⟩,⟨158489,1091729367400583⟩,⟨158537,2222270542041133⟩,⟨158617,303852779980659⟩,⟨158633,895094453891562⟩,⟨158657,2187214652434383⟩]
private def fs:Array ℕ:=#[31,5,3,0,11,3,5,73,3,0,17,3,0,7,3,11,5,3,0,23,3,5,47,3,0,0,3,7,79,3,13,5,3,137,7,3,5,11,3,0,0,3,23,13,3,179,5,3,7,149,3,5,0,3,0,7,3,89,0,3,367,5,3,0,0,3,5,0,3,7,11,3,163,83,3,59,5,3,17,0,3,5,13,3,29,109,3,0,23,3,7,5,3,19,0,3,5,7,3,0,353,3,293,11,3,0,5,3,13,257,3,5,17,3,11,0,3,0,7,3,0,5,3,107,31,3,5,43]
private theorem table : ∀ i:Fin 128,let z:=8*(19712+i.val)+1;let w:=fs[i.val]!;z∈bucket157696w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose157696w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:157696≤z) (hi:z<158720) : ∃ A∈bucket157696w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-19712,by omega⟩
  have eq : 8*(19712+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
