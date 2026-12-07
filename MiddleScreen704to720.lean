import PairUse
import PossiblePair5641
import PossiblePair5657
import PossiblePair5689
import PossiblePair5737
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle704to720 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:704≤p/8) (r:p/8<720) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[43,0,3,0,5,3,13,0,3,5,29,3,17,0,3,11]
  have table : ∀ i:Fin 16,let z:=8*(704+i.val)+1;let a:=fs[i.val]!;z∈([5641,5657,5689,5737] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-704,by omega⟩
  have e : 8*(704+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([5641,5657,5689,5737] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible5641 sel dp dm
  · exact possible5657 sel dp dm
  · exact possible5689 sel dp dm
  · exact possible5737 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
