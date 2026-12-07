import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket119808w1024:List RootData:=[⟨119809,696615044463661⟩,⟨119849,574450942781495⟩,⟨119881,1619632356924982⟩,⟨119921,907317010863271⟩,⟨119929,1213415719776928⟩,⟨119953,1063081143277362⟩,⟨119993,408912665138834⟩,⟨120017,831934371809473⟩,⟨120041,402768664493918⟩,⟨120049,663138327894050⟩,⟨120097,372971208088297⟩,⟨120121,493537538978439⟩,⟨120193,1121879472718562⟩,⟨120209,195863303703720⟩,⟨120233,1646861968957145⟩,⟨120401,1251662028358992⟩,⟨120473,786722289449165⟩,⟨120569,782210623690293⟩,⟨120577,613344963958863⟩,⟨120641,1450705286064677⟩,⟨120689,1664360269664280⟩,⟨120713,282786430807278⟩,⟨120721,1748072588201092⟩,⟨120737,1210358265963205⟩,⟨120817,349122753168821⟩]
private def fs:Array ℕ:=#[0,3,5,7,3,0,29,3,13,0,3,47,5,3,0,0,3,5,0,3,17,11,3,0,7,3,0,5,3,0,0,3,5,167,3,29,0,3,7,0,3,19,5,3,107,7,3,5,0,3,0,239,3,0,11,3,53,5,3,7,13,3,5,23,3,11,7,3,61,37,3,17,5,3,0,347,3,5,83,3,7,163,3,0,211,3,13,5,3,191,43,3,5,29,3,0,0,3,11,13,3,7,5,3,0,17,3,5,7,3,0,137,3,0,0,3,0,5,3,197,11,3,5,199,3,13,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(14976+i.val)+1;let w:=fs[i.val]!;z∈bucket119808w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose119808w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:119808≤z) (hi:z<120832) : ∃ A∈bucket119808w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14976,by omega⟩
  have eq : 8*(14976+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
