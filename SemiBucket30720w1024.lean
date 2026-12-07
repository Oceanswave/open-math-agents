import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket30720w1024:List RootData:=[⟨30809,22625994373605⟩,⟨30817,28090512012566⟩,⟨30841,21985807952299⟩,⟨30881,16715085224409⟩,⟨30937,29453076217793⟩,⟨30977,22192628756951⟩,⟨31033,1760267375575⟩,⟨31081,25434923551200⟩,⟨31121,7576812298987⟩,⟨31153,8712823890287⟩,⟨31177,826621408568⟩,⟨31193,6255619790738⟩,⟨31249,8362969253754⟩,⟨31321,3488589807514⟩,⟨31337,4736595511294⟩,⟨31393,11457359963081⟩,⟨31481,26618024200520⟩,⟨31489,18924053478600⟩,⟨31513,10360206938105⟩,⟨31601,29292569857740⟩,⟨31649,3471823690612⟩,⟨31657,21239720579800⟩,⟨31721,2022906014469⟩,⟨31729,24554214534628⟩]
private def fs:Array ℕ:=#[31,3,7,5,3,19,29,3,5,7,3,0,0,3,11,0,3,59,5,3,0,17,3,5,19,3,157,0,3,13,7,3,0,5,3,29,11,3,5,0,3,61,13,3,7,0,3,11,5,3,0,7,3,5,0,3,71,0,3,0,41,3,19,5,3,7,0,3,5,11,3,67,7,3,173,0,3,0,5,3,11,13,3,5,0,3,7,89,3,17,23,3,83,5,3,0,0,3,5,0,3,41,11,3,139,37,3,7,5,3,0,73,3,5,7,3,0,0,3,19,13,3,29,5,3,0,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(3840+i.val)+1;let w:=fs[i.val]!;z∈bucket30720w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose30720w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:30720≤z) (hi:z<31744) : ∃ A∈bucket30720w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-3840,by omega⟩
  have eq : 8*(3840+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
