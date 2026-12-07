import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket115712w1024:List RootData:=[⟨115769,1540102309669878⟩,⟨115777,1064841826177387⟩,⟨115793,853153498906888⟩,⟨115849,1396011041820605⟩,⟨115873,1390658007712444⟩,⟨116009,799149096033489⟩,⟨116041,575263457041966⟩,⟨116089,46181076103443⟩,⟨116113,560187634621888⟩,⟨116177,874744923592481⟩,⟨116201,290881488145447⟩,⟨116257,1133095669929389⟩,⟨116273,359988412073917⟩,⟨116329,315985978009935⟩,⟨116537,1397516169237152⟩,⟨116593,290856298762077⟩,⟨116657,441294160637123⟩,⟨116681,1436939589374143⟩,⟨116689,1290244443590956⟩]
private def fs:Array ℕ:=#[3,97,19,3,5,11,3,0,0,3,0,7,3,13,5,3,11,0,3,5,0,3,17,23,3,7,13,3,191,5,3,61,7,3,5,193,3,0,11,3,19,0,3,43,5,3,7,0,3,5,0,3,13,7,3,41,17,3,0,5,3,0,79,3,5,13,3,7,0,3,0,11,3,17,5,3,293,0,3,5,307,3,11,29,3,239,43,3,7,5,3,13,23,3,5,7,3,19,97,3,37,109,3,0,5,3,229,17,3,5,0,3,29,277,3,11,7,3,0,5,3,0,0,3,5,127,3,113]
private theorem table : ∀ i:Fin 128,let z:=8*(14464+i.val)+1;let w:=fs[i.val]!;z∈bucket115712w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose115712w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:115712≤z) (hi:z<116736) : ∃ A∈bucket115712w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-14464,by omega⟩
  have eq : 8*(14464+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
