import PairUse
import PossiblePair6329
import PossiblePair6337
import PossiblePair6353
import PossiblePair6361
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle784to800 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:784≤p/8) (r:p/8<800) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[3,11,19,3,5,59,3,0,0,3,0,0,3,7,5,3]
  have table : ∀ i:Fin 16,let z:=8*(784+i.val)+1;let a:=fs[i.val]!;z∈([6329,6337,6353,6361] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-784,by omega⟩
  have e : 8*(784+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([6329,6337,6353,6361] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact possible6329 sel dp dm
  · exact possible6337 sel dp dm
  · exact possible6353 sel dp dm
  · exact possible6361 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
