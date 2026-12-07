import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket26624w1024:List RootData:=[⟨26633,4809173257290⟩,⟨26641,7518980314732⟩,⟨26681,5854696543767⟩,⟨26713,10595582599978⟩,⟨26729,1820313877078⟩,⟨26737,11090506883963⟩,⟨26777,17144373089464⟩,⟨26801,4250405483365⟩,⟨26833,8726938863716⟩,⟨26849,1628538020946⟩,⟨26881,10077572817010⟩,⟨26921,5257343934768⟩,⟨26953,18971119938205⟩,⟨26993,3790454358260⟩,⟨27017,1404513666174⟩,⟨27073,8365095994991⟩,⟨27241,16095515799758⟩,⟨27281,17238706850010⟩,⟨27329,8865766352413⟩,⟨27337,14504673687124⟩,⟨27361,15214584836587⟩,⟨27409,15625679656267⟩,⟨27449,16102801884675⟩,⟨27457,4993867558964⟩,⟨27481,17561036275544⟩,⟨27529,11081454210950⟩,⟨27617,6859178656021⟩]
private def fs:Array ℕ:=#[3,0,0,3,19,5,3,0,13,3,5,0,3,0,0,3,31,7,3,0,5,3,0,17,3,5,0,3,0,107,3,7,0,3,13,5,3,0,7,3,5,0,3,149,53,3,0,13,3,0,5,3,7,11,3,5,0,3,103,7,3,19,37,3,11,5,3,157,101,3,5,71,3,7,17,3,113,0,3,97,5,3,0,29,3,5,11,3,0,0,3,17,0,3,7,5,3,11,0,3,5,7,3,0,0,3,83,0,3,31,5,3,13,0,3,5,59,3,19,11,3,41,7,3,0,5,3,131]
private theorem table : ∀ i:Fin 128,let z:=8*(3328+i.val)+1;let w:=fs[i.val]!;z∈bucket26624w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose26624w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:26624≤z) (hi:z<27648) : ∃ A∈bucket26624w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3328,by omega⟩
  have eq : 8*(3328+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
