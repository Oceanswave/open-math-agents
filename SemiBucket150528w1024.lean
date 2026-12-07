import SmallSemiprimePairs
namespace PowerfulEuclid.PrimeFactorBound.SmallSemiprime
open PowerfulEuclid.Three
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bucket150528w1024:List RootData:=[⟨150617,1713368345582885⟩,⟨150649,3079608565827513⟩,⟨150697,1376611356703187⟩,⟨150721,1809020454018468⟩,⟨150769,1109202225056087⟩,⟨150833,620345185051351⟩,⟨150881,2488977517465590⟩,⟨150889,2356394166804198⟩,⟨150929,738512918919828⟩,⟨150961,1991701812720761⟩,⟨151009,2599778986123052⟩,⟨151049,2163143926388839⟩,⟨151057,340331527709184⟩,⟨151121,3223926175580112⟩,⟨151153,870583734789417⟩,⟨151169,635277077531304⟩,⟨151201,525704752301886⟩,⟨151241,1936201716468455⟩,⟨151273,1531740692935203⟩,⟨151289,2390993184940302⟩,⟨151337,1644468262554743⟩,⟨151433,1607291148317067⟩,⟨151537,1365896702494683⟩]
private def fs:Array ℕ:=#[109,3,5,13,3,17,7,3,41,11,3,0,5,3,97,0,3,5,23,3,7,0,3,29,0,3,307,5,3,13,0,3,5,101,3,239,67,3,0,17,3,7,5,3,0,0,3,5,7,3,0,149,3,11,0,3,17,5,3,31,0,3,5,89,3,0,0,3,13,7,3,61,5,3,0,11,3,5,0,3,0,13,3,7,0,3,11,5,3,0,7,3,5,0,3,0,19,3,337,389,3,0,5,3,7,229,3,5,11,3,23,7,3,0,37,3,311,5,3,11,13,3,5,103,3,7,0,3]
private theorem table : ∀ i:Fin 128,let z:=8*(18816+i.val)+1;let w:=fs[i.val]!;z∈bucket150528w1024.map RootData.p ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
theorem choose150528w1024 {z:ℕ} (prime:z.Prime) (md:z%8=1) (lo:150528≤z) (hi:z<151552) : ∃ A∈bucket150528w1024,A.p=z:=by
  let i:Fin 128:=⟨z/8-18816,by omega⟩
  have eq : 8*(18816+i.val)+1=z:=by dsimp [i];omega
  have h:=table i
  dsimp only at h
  rw [eq] at h
  rcases h with v|one|⟨l,r,d⟩
  · exact List.mem_map.mp v
  · exact (prime.ne_one one).elim
  · rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
end PowerfulEuclid.PrimeFactorBound.SmallSemiprime
