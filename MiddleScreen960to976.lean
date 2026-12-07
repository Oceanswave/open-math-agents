import PairUse
import PossiblePair7681
import PossiblePair7753
import PossiblePair7793
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle960to976 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:960≤p/8) (r:p/8<976) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[0,3,43,5,3,7,59,3,5,0,3,17,7,3,0,29]
  have table : ∀ i:Fin 16,let z:=8*(960+i.val)+1;let a:=fs[i.val]!;z∈([7681,7753,7793] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-960,by omega⟩
  have e : 8*(960+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([7681,7753,7793] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact possible7681 sel dp dm
  · exact possible7753 sel dp dm
  · exact possible7793 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
