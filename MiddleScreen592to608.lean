import PairUse
import PossiblePair4793
import PossiblePair4801
import PossiblePair4817
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle592to608 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:592≤p/8) (r:p/8<608) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,5,7,3,19,17,3,0,0,3,0,5,3,47,13,3]
  have table : ∀ i:Fin 16,let z:=8*(592+i.val)+1;let a:=fs[i.val]!;z∈([4793,4801,4817] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-592,by omega⟩
  have e : 8*(592+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4793,4801,4817] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible4793 sel dp dm
  · exact possible4801 sel dp dm
  · exact possible4817 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
