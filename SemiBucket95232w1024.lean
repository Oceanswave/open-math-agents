import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket95232w1024:List RootData:=[⟨95233,476903631274045⟩,⟨95257,662050154239231⟩,⟨95273,420839673722437⟩,⟨95369,589778014594530⟩,⟨95393,848024854150258⟩,⟨95401,283806591782678⟩,⟨95441,693809560419833⟩,⟨95561,787024312662489⟩,⟨95569,855811756436210⟩,⟨95617,649089333358525⟩,⟨95633,299222463697608⟩,⟨95713,329254068157166⟩,⟨95737,386487162775588⟩,⟨95801,464520486955331⟩,⟨95857,163871045400431⟩,⟨95873,830407649482549⟩,⟨95881,253600080836760⟩,⟨95929,806874164515343⟩,⟨96001,453367471260271⟩,⟨96017,770231620999694⟩,⟨96097,315993594999500⟩,⟨96137,602298450576435⟩,⟨96233,333970871169966⟩]
private def fs:Array ℕ:=#[0,3,7,0,3,0,151,3,233,5,3,199,13,3,5,17,3,0,127,3,0,0,3,7,5,3,0,31,3,5,7,3,17,29,3,11,59,3,13,5,3,0,0,3,5,109,3,67,0,3,0,7,3,23,5,3,163,11,3,5,0,3,29,0,3,7,17,3,11,5,3,0,7,3,5,47,3,13,0,3,0,0,3,17,5,3,7,0,3,5,11,3,19,7,3,59,0,3,0,5,3,11,139,3,5,191,3,7,0,3,223,19,3,0,5,3,13,17,3,5,29,3,23,11,3,0,157,3]
private theorem table : ∀ i:Fin 128,let z:=8*(11904+i.val)+1;let w:=fs[i.val]!;z∈bucket95232w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose95232w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:95232≤z) (hi:z<96256) : ∃ A∈bucket95232w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11904,by omega⟩
  have eq : 8*(11904+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
