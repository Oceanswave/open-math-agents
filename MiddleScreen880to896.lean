import PairUse
import PossiblePair7057
import PossiblePair7121
import PossiblePair7129
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle880to896 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:880≤p/8) (r:p/8<896) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,7,0,3,11,73,3,47,5,3,0,0,3,5,23,3]
  have table : ∀ i:Fin 16,let z:=8*(880+i.val)+1;let a:=fs[i.val]!;z∈([7057,7121,7129] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-880,by omega⟩
  have e : 8*(880+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7057,7121,7129] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible7057 sel dp dm
  · exact possible7121 sel dp dm
  · exact possible7129 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
