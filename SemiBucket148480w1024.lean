import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket148480w1024:List RootData:=[⟨148513,473238188784435⟩,⟨148537,2952373866837297⟩,⟨148609,1445138704248190⟩,⟨148633,1395861907909282⟩,⟨148721,1620324028563866⟩,⟨148793,1867822114823550⟩,⟨148817,1727419953195101⟩,⟨148873,96140460437230⟩,⟨148913,428039709453924⟩,⟨148921,860621878143470⟩,⟨148961,2018479749076529⟩,⟨149033,2456489393930159⟩,⟨149057,1540444917871115⟩,⟨149113,1650686146302307⟩,⟨149153,1959119048546594⟩,⟨149161,204800276295296⟩,⟨149249,250327307978923⟩,⟨149257,1987339660922417⟩,⟨149297,157037861826733⟩,⟨149377,2434818122426197⟩,⟨149393,1065835589693681⟩,⟨149417,3016148562368873⟩,⟨149441,1922999295618815⟩,⟨149489,824137614034945⟩,⟨149497,260792266385976⟩]
private def fs:Array ℕ:=#[37,11,3,5,0,3,17,0,3,149,7,3,11,5,3,181,0,3,5,0,3,23,61,3,7,13,3,241,5,3,0,7,3,5,11,3,31,37,3,0,17,3,0,5,3,7,47,3,5,0,3,13,7,3,0,0,3,17,5,3,0,311,3,5,13,3,7,11,3,0,103,3,0,5,3,43,29,3,5,0,3,197,293,3,0,0,3,7,5,3,13,17,3,5,7,3,0,0,3,113,11,3,0,5,3,19,59,3,5,233,3,11,0,3,0,7,3,0,5,3,0,199,3,5,19,3,0,0]
private theorem table : ∀ i:Fin 128,let z:=8*(18560+i.val)+1;let w:=fs[i.val]!;z∈bucket148480w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose148480w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:148480≤z) (hi:z<149504) : ∃ A∈bucket148480w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18560,by omega⟩
  have eq : 8*(18560+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
