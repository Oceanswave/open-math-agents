import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket129024w1024:List RootData:=[⟨129049,727283682532226⟩,⟨129089,833086657879904⟩,⟨129097,715975821610279⟩,⟨129113,763948755744028⟩,⟨129121,1053418603539910⟩,⟨129169,961943284535040⟩,⟨129193,1808768507573332⟩,⟨129209,1697692458839923⟩,⟨129281,576050915746411⟩,⟨129289,1784150682655251⟩,⟨129313,1963938380530746⟩,⟨129361,1759130028950515⟩,⟨129401,241084686732457⟩,⟨129449,723824011938771⟩,⟨129457,148391867496145⟩,⟨129497,549149675904626⟩,⟨129529,1194513229725742⟩,⟨129553,354385771598335⟩,⟨129593,999351036754615⟩,⟨129641,307636579113323⟩,⟨129737,1013230235171219⟩,⟨129769,1127851673459444⟩,⟨129793,862135621017005⟩,⟨129841,2074739812271882⟩,⟨129937,958093031742159⟩,⟨129953,618971155663672⟩]
private def fs:Array ℕ:=#[5,3,11,0,3,5,7,3,0,0,3,0,0,3,29,5,3,53,0,3,5,0,3,0,11,3,13,7,3,19,5,3,0,0,3,5,0,3,23,13,3,7,0,3,67,5,3,0,7,3,5,71,3,0,0,3,43,11,3,0,5,3,7,0,3,5,0,3,11,7,3,0,29,3,227,5,3,0,13,3,5,31,3,7,23,3,19,73,3,0,5,3,17,0,3,5,0,3,271,43,3,11,0,3,7,5,3,23,193,3,5,7,3,41,0,3,0,13,3,59,5,3,71,11,3,5,17,3]
private theorem table : ∀ i:Fin 128,let z:=8*(16128+i.val)+1;let w:=fs[i.val]!;z∈bucket129024w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose129024w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:129024≤z) (hi:z<130048) : ∃ A∈bucket129024w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-16128,by omega⟩
  have eq : 8*(16128+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
