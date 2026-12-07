import PairUse
import PossiblePair8969
import PossiblePair9001
import PossiblePair9041
import PossiblePair9049
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1120to1136 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1120≤p/8) (r:p/8<1136) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,0,47,3,17,0,3,71,5,3,0,0,3,5,43,3]
  have table : ∀ i:Fin 16,let z:=8*(1120+i.val)+1;let a:=fs[i.val]!;z∈([8969,9001,9041,9049] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1120,by omega⟩
  have e : 8*(1120+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([8969,9001,9041,9049] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible8969 sel dp dm
  · exact possible9001 sel dp dm
  · exact possible9041 sel dp dm
  · exact possible9049 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
