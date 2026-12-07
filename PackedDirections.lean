import PrimeDirection
namespace PowerfulEuclid.PrimeFactorBound.Direction

def slot (B p a c : ℕ) : Bool :=
  if a=0 then decide (1<c ∧ c<p ∧ c∣p) else
    decide (0<c ∧ a.Coprime c ∧ H*(a+c)<p^3 ∧ p^3∣a^4+c^4) && clear B p a c

theorem slot_sound {B p a c : ℕ} (pr : p.Prime) (odd : p≠2) (ok : slot B p a c=true) :
    Excludes B p := by
  by_cases zero : a=0
  · simp only [slot,if_pos zero,decide_eq_true_eq] at ok
    rcases (Nat.dvd_prime pr).mp ok.2.2 with h|h <;> omega
  · simp only [slot,if_neg zero,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact clear_sound pr odd (by omega) ok.1.1 ok.1.2.1 ok.1.2.2.1 ok.1.2.2.2 ok.2

abbrev radix : ℕ := 281474976710656

def packed (B : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,_,_=>true
  | n+1,i,data=>slot B (8*i+1) (data%radix) ((data/radix)%radix) &&
      packed B n (i+1) (data/(radix*radix))

theorem packed_sound {B n base data j : ℕ} (ok : packed B n base data=true)
    (lo : base≤j) (hi : j<base+n) (pr : (8*j+1).Prime) (odd : 8*j+1≠2) :
    Excludes B (8*j+1) := by
  induction n generalizing base data with
  | zero=>omega
  | succ n ih=>
    obtain ⟨one,tail⟩:=Bool.and_eq_true_iff.mp ok
    rcases eq_or_lt_of_le lo with rfl|next
    · exact slot_sound pr odd one
    · exact ih tail next (by omega)

def groups (B width : ℕ) : ℕ→List ℕ→Bool
  | _,[]=>true
  | base,z::zs=>packed B width base z && groups B width (base+width) zs

theorem groups_sound {B width base p : ℕ} {ds : List ℕ} (ok : groups B width base ds=true)
    (lo : base≤p/8) (hi : p/8<base+width*ds.length) (pr : p.Prime) (md : p%8=1) :
    Excludes B p := by
  induction ds generalizing base with
  | nil=>simp at hi;omega
  | cons z zs ih=>
    obtain ⟨one,tail⟩:=Bool.and_eq_true_iff.mp ok
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at hi
    by_cases inside : p/8<base+width
    · have val : 8*(p/8)+1=p:=by omega
      exact val ▸ packed_sound one lo inside (val.symm ▸ pr) (by omega)
    · exact ih tail (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.Direction

