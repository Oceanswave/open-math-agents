import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket41984w1024:List RootData:=[⟨42017,13356901608016⟩,⟨42073,52243810753688⟩,⟨42089,22893598790672⟩,⟨42169,61847766136302⟩,⟨42193,51487079157808⟩,⟨42209,11568424800556⟩,⟨42257,24420575081669⟩,⟨42281,36836865656723⟩,⟨42337,38147140717682⟩,⟨42409,4870987878042⟩,⟨42433,43580508576483⟩,⟨42457,1519415080771⟩,⟨42473,19588739057184⟩,⟨42569,28866240380667⟩,⟨42577,9289283834837⟩,⟨42641,60941254696085⟩,⟨42649,77452016380221⟩,⟨42689,8909860704221⟩,⟨42697,23165630194328⟩,⟨42737,72828592434992⟩,⟨42793,51740129181785⟩,⟨42841,73392643148025⟩,⟨42929,1528974601426⟩,⟨42937,11891415167637⟩,⟨42953,8215933043789⟩,⟨42961,73395810050813⟩]
private def fs:Array ℕ:=#[3,7,97,3,0,5,3,17,7,3,5,0,3,0,11,3,23,73,3,29,5,3,7,0,3,5,0,3,0,7,3,157,53,3,0,5,3,0,13,3,5,17,3,7,0,3,41,11,3,31,5,3,109,0,3,5,0,3,11,0,3,0,23,3,7,5,3,101,71,3,5,7,3,0,0,3,191,13,3,19,5,3,0,0,3,5,139,3,0,0,3,11,7,3,0,5,3,61,19,3,5,0,3,13,47,3,7,0,3,17,5,3,137,7,3,5,13,3,0,0,3,0,0,3,11,5,3,7]
private theorem table : ∀ i:Fin 128,let z:=8*(5248+i.val)+1;let w:=fs[i.val]!;z∈bucket41984w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose41984w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:41984≤z) (hi:z<43008) : ∃ A∈bucket41984w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-5248,by omega⟩
  have eq : 8*(5248+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
