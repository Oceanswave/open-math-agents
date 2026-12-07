import PairUse
import PossiblePair4889
import PossiblePair4937
import PossiblePair4969
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle608to624 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:608≤p/8) (r:p/8<624) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,11,3,0,59,3,17,7,3,0,5,3,11,0,3,5]
  have table : ∀ i:Fin 16,let z:=8*(608+i.val)+1;let a:=fs[i.val]!;z∈([4889,4937,4969] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-608,by omega⟩
  have e : 8*(608+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4889,4937,4969] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible4889 sel dp dm
  · exact possible4937 sel dp dm
  · exact possible4969 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
