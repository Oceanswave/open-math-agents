import PairUse
import PossiblePair1553
import PossiblePair1601
import PossiblePair1609
import PossiblePair1657
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle192to208 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:192≤p/8) (r:p/8<208) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[29,3,0,7,3,19,5,3,0,0,3,5,23,3,17,0]
  have table : ∀ i:Fin 16,let z:=8*(192+i.val)+1;let a:=fs[i.val]!;z∈([1553,1601,1609,1657] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-192,by omega⟩
  have e : 8*(192+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1553,1601,1609,1657] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1553 sel dp dm
  · exact possible1601 sel dp dm
  · exact possible1609 sel dp dm
  · exact possible1657 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
