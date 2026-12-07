import PairUse
import PossiblePair9473
import PossiblePair9497
import PossiblePair9521
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle1184to1200 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:1184≤p/8) (r:p/8<1200) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,19,3,0,5,3,0,13,3,5,41,3,7,61,3,53]
  have table : ∀ i:Fin 16,let z:=8*(1184+i.val)+1;let a:=fs[i.val]!;z∈([9473,9497,9521] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-1184,by omega⟩
  have e : 8*(1184+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([9473,9497,9521] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible9473 sel dp dm
  · exact possible9497 sel dp dm
  · exact possible9521 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
