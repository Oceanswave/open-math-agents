import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket112640w1024:List RootData:=[⟨112657,49519003299881⟩,⟨112913,269670966616289⟩,⟨112921,1171158591003289⟩,⟨113017,1422952713839532⟩,⟨113041,858430058806364⟩,⟨113081,760065597333391⟩,⟨113089,598957570756488⟩,⟨113153,960154106039479⟩,⟨113161,1335773836513652⟩,⟨113177,1035569682777380⟩,⟨113209,1365317406022133⟩,⟨113233,840483693187882⟩,⟨113329,358382014358064⟩,⟨113417,146709706424896⟩,⟨113489,280241042078836⟩,⟨113497,872132205219572⟩,⟨113513,169816058598174⟩,⟨113537,1133314117800436⟩,⟨113657,835312735115899⟩]
private def fs:Array ℕ:=#[3,127,0,3,11,281,3,13,5,3,7,139,3,5,47,3,23,7,3,149,13,3,101,5,3,19,11,3,5,41,3,7,17,3,0,0,3,11,5,3,37,173,3,5,19,3,13,0,3,17,0,3,7,5,3,0,0,3,5,7,3,29,23,3,0,0,3,0,5,3,11,0,3,5,0,3,269,37,3,227,7,3,19,5,3,13,0,3,5,263,3,73,11,3,7,151,3,0,5,3,17,7,3,5,53,3,0,0,3,0,61,3,0,5,3,7,337,3,5,29,3,103,7,3,13,11,3,0]
private theorem table : ∀ i:Fin 128,let z:=8*(14080+i.val)+1;let w:=fs[i.val]!;z∈bucket112640w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose112640w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:112640≤z) (hi:z<113664) : ∃ A∈bucket112640w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14080,by omega⟩
  have eq : 8*(14080+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
