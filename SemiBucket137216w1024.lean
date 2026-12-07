import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket137216w1024:List RootData:=[⟨137273,568342664090071⟩,⟨137321,2324751376101919⟩,⟨137353,2289120345007656⟩,⟨137369,355234899674564⟩,⟨137393,1451908204475054⟩,⟨137537,893525676979211⟩,⟨137593,1626798025022078⟩,⟨137633,764812199052744⟩,⟨137713,1131057360424983⟩,⟨137737,192852370803144⟩,⟨137777,2469114582418060⟩,⟨137849,767535617312987⟩,⟨137873,2453739383327363⟩,⟨137993,2520532815043609⟩,⟨138041,512480781102166⟩,⟨138113,639132746142403⟩,⟨138209,418375879286523⟩]
private def fs:Array ℕ:=#[3,5,37,3,7,29,3,0,107,3,251,5,3,0,191,3,5,0,3,0,17,3,0,11,3,7,5,3,167,13,3,5,7,3,11,359,3,17,113,3,0,5,3,151,47,3,5,0,3,23,19,3,0,7,3,13,5,3,131,157,3,5,0,3,43,0,3,7,13,3,0,5,3,41,7,3,5,337,3,0,31,3,0,173,3,73,5,3,7,11,3,5,29,3,13,7,3,0,59,3,11,5,3,0,127,3,5,13,3,7,197,3,0,37,3,107,5,3,23,233,3,5,11,3,0,89,3,137]
private theorem table : ∀ i:Fin 128,let z:=8*(17152+i.val)+1;let w:=fs[i.val]!;z∈bucket137216w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose137216w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:137216≤z) (hi:z<138240) : ∃ A∈bucket137216w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-17152,by omega⟩
  have eq : 8*(17152+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
