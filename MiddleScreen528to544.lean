import PairUse
import PossiblePair4241
import PossiblePair4273
import PossiblePair4289
import PossiblePair4297
import PossiblePair4337
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem middle528to544 {p d : ℕ} (prime:p.Prime) (md:p%8=1) (sel:Possible p d) (dp:d.Prime) (dm:d%8=1) (l:528≤p/8) (r:p/8<544) : ExcludesPrime (p*d) := by
  let fs : Array ℕ:=#[5,3,0,7,3,5,0,3,0,0,3,19,29,3,0,5]
  have table : ∀ i:Fin 16,let z:=8*(528+i.val)+1;let a:=fs[i.val]!;z∈([4241,4273,4289,4297,4337] : List ℕ) ∨ z=1 ∨ (1<a ∧ a<z ∧ a∣z):=by decide +kernel
  let i:Fin 16:=⟨p/8-528,by omega⟩
  have e : 8*(528+i.val)+1=p:=by dsimp [i];omega
  have t:=table i
  dsimp only at t
  rw [e] at t
  have mem : p∈([4241,4273,4289,4297,4337] : List ℕ):=by
    rcases t with yes|one|⟨a,b,dv⟩
    · exact yes
    · exact (prime.ne_one one).elim
    · rcases (Nat.dvd_prime prime).mp dv with h|h <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact possible4241 sel dp dm
  · exact possible4273 sel dp dm
  · exact possible4289 sel dp dm
  · exact possible4297 sel dp dm
  · exact possible4337 sel dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
