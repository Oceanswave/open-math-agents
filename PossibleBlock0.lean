import PossiblePair17
import PossiblePair41
import PossiblePair73
import PossiblePair89
import PossiblePair97
import PossiblePair113
import PossiblePair137
import PossiblePair193
import PossiblePair233
import PossiblePair241
import PossiblePair257
import PossiblePair281
import PossiblePair313
import PossiblePair337
import PossiblePair353
import PossiblePair401
import PossiblePair409
import PossiblePair433
import PossiblePair449
import PossiblePair457
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possibleBlock0 {p d : ℕ} (prime : p.Prime) (mod : p%8=1) (inside : Possible p d) (dp : d.Prime) (dm : d%8=1) (lo : 0≤p/8) (hi : p/8<64) : ExcludesPrime (p*d) := by
  let i : Fin 64 := ⟨p/8-0,by omega⟩
  have row : ∀ j : Fin 64, (8*(0+j.val)+1).Prime → (8*(0+j.val)+1)∈([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457] : List ℕ) := by decide +kernel
  have back : 8*(0+i.val)+1=p:=by dsimp [i];omega
  have mem : p∈([17,41,73,89,97,113,137,193,233,241,257,281,313,337,353,401,409,433,449,457] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact possible17 inside dp dm
  · exact possible41 inside dp dm
  · exact possible73 inside dp dm
  · exact possible89 inside dp dm
  · exact possible97 inside dp dm
  · exact possible113 inside dp dm
  · exact possible137 inside dp dm
  · exact possible193 inside dp dm
  · exact possible233 inside dp dm
  · exact possible241 inside dp dm
  · exact possible257 inside dp dm
  · exact possible281 inside dp dm
  · exact possible313 inside dp dm
  · exact possible337 inside dp dm
  · exact possible353 inside dp dm
  · exact possible401 inside dp dm
  · exact possible409 inside dp dm
  · exact possible433 inside dp dm
  · exact possible449 inside dp dm
  · exact possible457 inside dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
