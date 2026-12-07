import PairUse
import PossiblePair6449
import PossiblePair6473
import PossiblePair6481
import PossiblePair6521
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle800to816 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:800≤p/8) (r:p/8<816) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[37,13,3,5,7,3,0,11,3,0,0,3,73,5,3,0]
  have table : ∀ i:Fin 16,let z:=8*(800+i.val)+1;let a:=fs[i.val]!;z∈([6449,6473,6481,6521] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-800,by omega⟩
  have e : 8*(800+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6449,6473,6481,6521] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6449 sel dp dm
  · exact possible6473 sel dp dm
  · exact possible6481 sel dp dm
  · exact possible6521 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
