import PairUse
import PossiblePair6529
import PossiblePair6553
import PossiblePair6569
import PossiblePair6577
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle816to832 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:816≤p/8) (r:p/8<832) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,5,0,3,0,0,3,19,7,3,13,5,3,29,61]
  have table : ∀ i:Fin 16,let z:=8*(816+i.val)+1;let a:=fs[i.val]!;z∈([6529,6553,6569,6577] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-816,by omega⟩
  have e : 8*(816+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6529,6553,6569,6577] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6529 sel dp dm
  · exact possible6553 sel dp dm
  · exact possible6569 sel dp dm
  · exact possible6577 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
