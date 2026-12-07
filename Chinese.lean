import Hensel

namespace PowerfulCRT

/-- A complete residue list may be composed without retesting every integer
up to the product modulus. Values are canonical nonnegative residues. -/
def Covers (m : ℕ) (rs : List ℕ) : Prop :=
  ∀ x : ℕ, m ∣ x^4+1 → x%m ∈ rs

theorem base : Covers 1 [0] := by simp [Covers,Nat.mod_one]

def combine (m n : ℕ) (co : m.Coprime n) (as bs : List ℕ) :=
  as.flatMap fun a => bs.map fun b => (Nat.chineseRemainder co a b).val

theorem product {m n : ℕ} {as bs : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (co : m.Coprime n) (A : Covers m as) (B : Covers n bs) :
    Covers (m*n) (combine m n co as bs) := by
  intro x root
  have a := A x ((dvd_mul_right m n).trans root)
  have b := B x ((dvd_mul_left n m).trans root)
  have eq := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq x m).symm (Nat.mod_modEq x n).symm
  have lt := Nat.chineseRemainder_lt_mul co (x%m) (x%n) hm.ne' hn.ne'
  change x%(m*n)=_%(m*n) at eq
  rw [Nat.mod_eq_of_lt lt] at eq
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,eq.symm⟩⟩

def signs {m : ℕ} (r : ZMod m) : List ℕ :=
  [r.val,(-r).val,(r^3).val, (-(r^3)).val]

theorem primeCube {p : ℕ} (prime : p.Prime) (odd : p≠2) (r : ZMod (p^3))
    (valid : r^4= -1) : Covers (p^3) (signs r) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro x hx
  have zero := (ZMod.natCast_eq_zero_iff (x^4+1) (p^3)).mpr hx
  push_cast at zero
  have root : (x:ZMod (p^3))^4= -1 := by linear_combination zero
  rcases PowerfulHensel.four_roots_prime_power prime odd (by decide) root valid with h|h|h|h <;>
    have e := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at e <;> simp [signs,e]

end PowerfulCRT
