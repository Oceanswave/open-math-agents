import PairUse
import PossiblePair5897
import PossiblePair5953
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle736to752 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:736≤p/8) (r:p/8<752) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,0,5,3,31,7,3,5,0,3,47,43,3,13,17,3]
  have table : ∀ i:Fin 16,let z:=8*(736+i.val)+1;let a:=fs[i.val]!;z∈([5897,5953] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-736,by omega⟩
  have e : 8*(736+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5897,5953] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact possible5897 sel dp dm
  · exact possible5953 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
