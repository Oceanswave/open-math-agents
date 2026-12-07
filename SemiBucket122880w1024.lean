import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket122880w1024:List RootData:=[⟨122921,1206124935695734⟩,⟨122929,470561021503558⟩,⟨122953,752381474834902⟩,⟨123001,458175379040378⟩,⟨123017,1414928840682062⟩,⟨123049,383196720320332⟩,⟨123113,724101165223699⟩,⟨123121,1714980891851895⟩,⟨123169,1791449979443786⟩,⟨123209,1548155786490460⟩,⟨123217,111614663008309⟩,⟨123289,1338416972432659⟩,⟨123377,410550151159566⟩,⟨123401,346586086959603⟩,⟨123433,1075680118352548⟩,⟨123449,1592943990300549⟩,⟨123457,224801827560805⟩,⟨123553,1521021559566078⟩,⟨123593,1557441395359956⟩,⟨123601,1525749030013773⟩,⟨123737,634427910091761⟩,⟨123817,257032768446291⟩,⟨123833,242056527886677⟩]
private def fs:Array ℕ:=#[11,3,59,5,3,0,0,3,5,0,3,7,31,3,13,0,3,0,5,3,41,0,3,5,23,3,83,13,3,0,0,3,7,5,3,79,0,3,5,7,3,0,0,3,11,251,3,23,5,3,43,0,3,5,317,3,19,29,3,293,7,3,0,5,3,0,11,3,5,0,3,0,0,3,7,19,3,11,5,3,149,7,3,5,0,3,29,191,3,0,0,3,13,5,3,7,53,3,5,11,3,179,7,3,193,13,3,0,5,3,11,61,3,5,79,3,7,0,3,0,59,3,211,5,3,73,229,3]
private theorem table : ∀ i:Fin 128,let z:=8*(15360+i.val)+1;let w:=fs[i.val]!;z∈bucket122880w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose122880w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:122880≤z) (hi:z<123904) : ∃ A∈bucket122880w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-15360,by omega⟩
  have eq : 8*(15360+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
