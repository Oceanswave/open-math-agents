import PairUse
import PossiblePair9137
import PossiblePair9161
import PossiblePair9209
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1136to1152 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1136≤p/8) (r:p/8<1152) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[61,11,3,13,7,3,0,5,3,0,53,3,5,29,3,0]
  have table : ∀ i:Fin 16,let z:=8*(1136+i.val)+1;let a:=fs[i.val]!;z∈([9137,9161,9209] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1136,by omega⟩
  have e : 8*(1136+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9137,9161,9209] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible9137 sel dp dm
  · exact possible9161 sel dp dm
  · exact possible9209 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
