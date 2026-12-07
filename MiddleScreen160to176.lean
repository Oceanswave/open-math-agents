import PairUse
import PossiblePair1289
import PossiblePair1297
import PossiblePair1321
import PossiblePair1361
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle160to176 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:160≤p/8) (r:p/8<176) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,0,0,3,13,0,3,7,5,3,0,37,3,5,7,3]
  have table : ∀ i:Fin 16,let z:=8*(160+i.val)+1;let a:=fs[i.val]!;z∈([1289,1297,1321,1361] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-160,by omega⟩
  have e : 8*(160+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([1289,1297,1321,1361] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible1289 sel dp dm
  · exact possible1297 sel dp dm
  · exact possible1321 sel dp dm
  · exact possible1361 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
