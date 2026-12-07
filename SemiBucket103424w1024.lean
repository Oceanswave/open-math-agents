import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket103424w1024:List RootData:=[⟨103457,418259625716442⟩,⟨103529,465119302834209⟩,⟨103553,1026274235153095⟩,⟨103561,123502800851289⟩,⟨103577,782091586503083⟩,⟨103657,1052203426435708⟩,⟨103681,426812559158236⟩,⟨103769,927779253171385⟩,⟨103801,607409288507300⟩,⟨103841,308895444166596⟩,⟨103889,215512405022068⟩,⟨103913,323097669248060⟩,⟨103969,184663479407592⟩,⟨103993,146479150822313⟩,⟨104009,446445362226235⟩,⟨104033,1061505660598177⟩,⟨104089,602801865346353⟩,⟨104113,1074731754668855⟩,⟨104161,86828751546922⟩,⟨104233,781123973609849⟩,⟨104281,457333810619650⟩,⟨104297,264251474190874⟩,⟨104369,183191658594645⟩,⟨104393,257242293494405⟩,⟨104417,563873408564138⟩]
private def fs:Array ℕ:=#[3,11,13,3,0,5,3,7,37,3,5,17,3,0,7,3,0,0,3,0,5,3,211,11,3,5,31,3,7,0,3,43,0,3,11,5,3,19,47,3,5,13,3,0,157,3,271,0,3,7,5,3,0,29,3,5,7,3,0,107,3,0,17,3,23,5,3,11,0,3,5,0,3,0,41,3,0,7,3,17,5,3,29,0,3,5,0,3,31,11,3,7,0,3,19,5,3,79,7,3,5,0,3,61,137,3,13,0,3,0,5,3,7,17,3,5,241,3,0,7,3,0,11,3,0,5,3,71]
private theorem table : ∀ i:Fin 128,let z:=8*(12928+i.val)+1;let w:=fs[i.val]!;z∈bucket103424w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose103424w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:103424≤z) (hi:z<104448) : ∃ A∈bucket103424w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-12928,by omega⟩
  have eq : 8*(12928+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
