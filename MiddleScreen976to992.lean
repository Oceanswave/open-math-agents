import PairUse
import PossiblePair7817
import PossiblePair7841
import PossiblePair7873
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle976to992 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:976≤p/8) (r:p/8<992) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,0,5,3,0,47,3,5,0,3,7,53,3,41,89,3]
  have table : ∀ i:Fin 16,let z:=8*(976+i.val)+1;let a:=fs[i.val]!;z∈([7817,7841,7873] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-976,by omega⟩
  have e : 8*(976+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7817,7841,7873] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible7817 sel dp dm
  · exact possible7841 sel dp dm
  · exact possible7873 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
