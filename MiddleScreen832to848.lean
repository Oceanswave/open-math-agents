import PairUse
import PossiblePair6673
import PossiblePair6689
import PossiblePair6737
import PossiblePair6761
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle832to848 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:832≤p/8) (r:p/8<848) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,5,0,3,0,37,3,7,11,3,0,5,3,0,7,3]
  have table : ∀ i:Fin 16,let z:=8*(832+i.val)+1;let a:=fs[i.val]!;z∈([6673,6689,6737,6761] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-832,by omega⟩
  have e : 8*(832+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6673,6689,6737,6761] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6673 sel dp dm
  · exact possible6689 sel dp dm
  · exact possible6737 sel dp dm
  · exact possible6761 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
