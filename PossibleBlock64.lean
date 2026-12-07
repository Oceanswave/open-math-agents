import PossiblePair521
import PossiblePair569
import PossiblePair577
import PossiblePair593
import PossiblePair601
import PossiblePair617
import PossiblePair641
import PossiblePair673
import PossiblePair761
import PossiblePair769
import PossiblePair809
import PossiblePair857
import PossiblePair881
import PossiblePair929
import PossiblePair937
import PossiblePair953
import PossiblePair977
import PossiblePair1009
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem possibleBlock64 {p d : ℕ} (prime : p.Prime) (mod : p%8=1) (inside : Possible p d) (dp : d.Prime) (dm : d%8=1) (lo : 64≤p/8) (hi : p/8<128) : ExcludesPrime (p*d) := by
  let i : Fin 64 := ⟨p/8-64,by omega⟩
  let witnesses : Array ℕ:=#[3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3,23,7,3,11,5,3,0,0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7,3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3]
  have tab : ∀ j : Fin 64,let z:=8*(64+j.val)+1;let w:=witnesses[j.val]!;z∈([521,569,577,593,601,617,641,673,761,769,809,857,881,929,937,953,977,1009] : List ℕ) ∨ z=1 ∨ (1<w ∧ w<z ∧ w∣z):=by decide +kernel
  have row : ∀ j : Fin 64, (8*(64+j.val)+1).Prime → (8*(64+j.val)+1)∈([521,569,577,593,601,617,641,673,761,769,809,857,881,929,937,953,977,1009] : List ℕ):=by
    intro t pt
    rcases tab t with yes|one|⟨lo,hi,dv⟩
    · exact yes
    · exact (pt.ne_one one).elim
    · rcases (Nat.dvd_prime pt).mp dv with a|b <;> omega
  have back : 8*(64+i.val)+1=p:=by dsimp [i];omega
  have mem : p∈([521,569,577,593,601,617,641,673,761,769,809,857,881,929,937,953,977,1009] : List ℕ) := back ▸ row i (back.symm ▸ prime)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact possible521 inside dp dm
  · exact possible569 inside dp dm
  · exact possible577 inside dp dm
  · exact possible593 inside dp dm
  · exact possible601 inside dp dm
  · exact possible617 inside dp dm
  · exact possible641 inside dp dm
  · exact possible673 inside dp dm
  · exact possible761 inside dp dm
  · exact possible769 inside dp dm
  · exact possible809 inside dp dm
  · exact possible857 inside dp dm
  · exact possible881 inside dp dm
  · exact possible929 inside dp dm
  · exact possible937 inside dp dm
  · exact possible953 inside dp dm
  · exact possible977 inside dp dm
  · exact possible1009 inside dp dm
end PowerfulEuclid.PrimeFactorBound.SmallComplement
