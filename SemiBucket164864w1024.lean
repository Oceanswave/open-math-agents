import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket164864w1024:List RootData:=[⟨164881,3807437402232445⟩,⟨164953,3428525942210153⟩,⟨165001,3819606271240489⟩,⟨165041,3026045812236344⟩,⟨165049,1708796279995674⟩,⟨165089,3876498856732893⟩,⟨165161,3186873918638364⟩,⟨165233,1357298768505514⟩,⟨165313,3885576281140366⟩,⟨165449,3529847385625378⟩,⟨165457,2288738415882494⟩,⟨165553,338895341729632⟩,⟨165569,602512057700270⟩,⟨165601,3752220969382196⟩,⟨165617,4336276362192992⟩,⟨165673,1763762014327231⟩,⟨165713,3757260316287254⟩,⟨165721,3425021900159101⟩,⟨165817,433950732426152⟩,⟨165833,2066640377334972⟩,⟨165857,1626068627036779⟩]
private def fs:Array ℕ:=#[3,79,0,3,269,5,3,83,131,3,5,0,3,7,19,3,139,0,3,47,5,3,0,0,3,5,383,3,0,29,3,13,11,3,7,5,3,0,331,3,5,7,3,11,13,3,0,149,3,17,5,3,19,67,3,5,0,3,29,101,3,37,7,3,59,5,3,193,251,3,5,19,3,0,0,3,7,127,3,167,5,3,103,7,3,5,0,3,0,23,3,43,0,3,0,5,3,7,11,3,5,0,3,223,7,3,0,0,3,11,5,3,23,47,3,5,29,3,7,0,3,0,13,3,0,5,3,31]
private theorem table : ∀ i:Fin 128,let z:=8*(20608+i.val)+1;let w:=fs[i.val]!;z∈bucket164864w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose164864w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:164864≤z) (hi:z<165888) : ∃ A∈bucket164864w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-20608,by omega⟩
  have eq : 8*(20608+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
