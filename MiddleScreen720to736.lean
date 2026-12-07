import PairUse
import PossiblePair5801
import PossiblePair5849
import PossiblePair5857
import PossiblePair5881
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle720to736 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:720≤p/8) (r:p/8<736) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[7,3,53,5,3,0,37,3,5,19,3,0,0,3,7,0]
  have table : ∀ i:Fin 16,let z:=8*(720+i.val)+1;let a:=fs[i.val]!;z∈([5801,5849,5857,5881] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-720,by omega⟩
  have e : 8*(720+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5801,5849,5857,5881] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible5801 sel dp dm
  · exact possible5849 sel dp dm
  · exact possible5857 sel dp dm
  · exact possible5881 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
