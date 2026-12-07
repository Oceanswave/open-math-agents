import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket91136w1024:List RootData:=[⟨91153,212527518637468⟩,⟨91193,643395220949187⟩,⟨91249,214620595788150⟩,⟨91297,512372238602238⟩,⟨91369,50946301148506⟩,⟨91393,383422396245679⟩,⟨91433,407243039156779⟩,⟨91457,134208443013274⟩,⟨91513,159527230756426⟩,⟨91529,491280046266230⟩,⟨91577,690865458277252⟩,⟨91673,66419503527410⟩,⟨91753,13412098953199⟩,⟨91801,169145272689158⟩,⟨91841,151297079710338⟩,⟨91873,364333999994531⟩,⟨91921,92292131142191⟩,⟨91961,142304892236616⟩,⟨91969,465840778058316⟩,⟨92009,292230897588252⟩,⟨92033,728704821530958⟩,⟨92041,743378664639330⟩,⟨92153,121301248441738⟩]
private def fs:Array ℕ:=#[3,5,0,3,13,73,3,0,11,3,7,5,3,23,0,3,5,7,3,11,0,3,127,29,3,149,5,3,103,0,3,5,0,3,17,113,3,0,7,3,0,5,3,13,191,3,5,0,3,0,239,3,7,19,3,0,5,3,139,7,3,5,43,3,37,151,3,0,17,3,47,5,3,7,11,3,5,0,3,163,7,3,13,0,3,11,5,3,0,53,3,5,0,3,7,13,3,107,0,3,89,5,3,0,0,3,5,11,3,0,19,3,0,0,3,7,5,3,11,17,3,5,7,3,181,199,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(11392+i.val)+1;let w:=fs[i.val]!;z∈bucket91136w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose91136w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:91136≤z) (hi:z<92160) : ∃ A∈bucket91136w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-11392,by omega⟩
  have eq : 8*(11392+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
