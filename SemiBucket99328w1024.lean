import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket99328w1024:List RootData:=[⟨99377,737052369148579⟩,⟨99401,401842799137558⟩,⟨99409,323187288583599⟩,⟨99497,28240857933476⟩,⟨99529,157557626823310⟩,⟨99577,368553718390543⟩,⟨99689,862889324931783⟩,⟨99713,387534485914146⟩,⟨99721,293562451496624⟩,⟨99761,113919127757653⟩,⟨99793,926691312912744⟩,⟨99809,656581791900465⟩,⟨99817,644530324373373⟩,⟨99833,811904271523588⟩,⟨99881,421253794454903⟩,⟨99929,7408226020533⟩,⟨99961,773704647418375⟩,⟨100049,889785272689197⟩,⟨100057,853477777374597⟩,⟨100129,567772188312805⟩,⟨100153,479671128593807⟩,⟨100169,887056124332573⟩,⟨100193,737290814024621⟩,⟨100297,17148147210578⟩,⟨100313,752757189757788⟩]
private def fs:Array ℕ:=#[71,7,3,73,67,3,0,5,3,0,0,3,5,17,3,7,271,3,11,53,3,0,5,3,23,0,3,5,113,3,17,0,3,13,103,3,7,5,3,37,11,3,5,7,3,0,13,3,0,0,3,11,5,3,0,19,3,5,0,3,0,0,3,0,7,3,61,5,3,0,23,3,5,11,3,0,37,3,7,0,3,17,5,3,11,7,3,5,167,3,0,0,3,19,41,3,199,5,3,7,0,3,5,0,3,0,7,3,0,97,3,13,5,3,59,17,3,5,197,3,7,0,3,0,13,3,269,5]
private theorem table : ∀ i:Fin 128,let z:=8*(12416+i.val)+1;let w:=fs[i.val]!;z∈bucket99328w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose99328w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:99328≤z) (hi:z<100352) : ∃ A∈bucket99328w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12416,by omega⟩
  have eq : 8*(12416+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
