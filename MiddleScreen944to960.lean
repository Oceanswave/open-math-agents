import PairUse
import PossiblePair7561
import PossiblePair7577
import PossiblePair7649
import PossiblePair7673
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle944to960 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:944≤p/8) (r:p/8<960) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[7,0,3,0,5,3,11,7,3,5,17,3,0,13,3,0]
  have table : ∀ i:Fin 16,let z:=8*(944+i.val)+1;let a:=fs[i.val]!;z∈([7561,7577,7649,7673] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-944,by omega⟩
  have e : 8*(944+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7561,7577,7649,7673] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible7561 sel dp dm
  · exact possible7577 sel dp dm
  · exact possible7649 sel dp dm
  · exact possible7673 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
