import PackedDirections
namespace PowerfulEuclid.PrimeFactorBound.Direction
def packed16 (B : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_=>true
  | n+1,i,data=>slot B (16*i+1) (data%radix) ((data/radix)%radix) &&
      packed16 B n (i+1) (data/(radix*radix))

theorem packed16_sound {B n base data j : ℕ} (ok : packed16 B n base data=true)
    (lo : base≤j) (hi : j<base+n) (pr : (16*j+1).Prime) (odd : 16*j+1≠2) :
    Excludes B (16*j+1) := by
  induction n generalizing base data with
  | zero=>omega
  | succ n ih=>
    obtain ⟨one,tail⟩:=Bool.and_eq_true_iff.mp ok
    rcases eq_or_lt_of_le lo with rfl|next
    · exact slot_sound pr odd one
    · exact ih tail next (by omega)

def groups16 (B width : ℕ) : ℕ→List ℕ→Bool
  | _,[]=>true
  | base,z::zs=>packed16 B width base z && groups16 B width (base+width) zs

theorem groups16_sound {B width base p : ℕ} {ds : List ℕ} (ok : groups16 B width base ds=true)
    (lo : base≤p/16) (hi : p/16<base+width*ds.length) (pr : p.Prime) (md : p%16=1) :
    Excludes B p := by
  induction ds generalizing base with
  | nil=>simp at hi;omega
  | cons z zs ih=>
    obtain ⟨one,tail⟩:=Bool.and_eq_true_iff.mp ok
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hi
    by_cases inside : p/16<base+width
    · have val : 16*(p/16)+1=p:=by omega
      exact val ▸ packed16_sound one lo inside (val.symm ▸ pr) (by omega)
    · exact ih tail (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.Direction

