import PairUse
import PossiblePair9769
import PossiblePair9817
import PossiblePair9833
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1216to1232 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1216≤p/8) (r:p/8<1232) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,7,5,3,43,0,3,5,7,3,17,0,3,0,13,3]
  have table : ∀ i:Fin 16,let z:=8*(1216+i.val)+1;let a:=fs[i.val]!;z∈([9769,9817,9833] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1216,by omega⟩
  have e : 8*(1216+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9769,9817,9833] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible9769 sel dp dm
  · exact possible9817 sel dp dm
  · exact possible9833 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
