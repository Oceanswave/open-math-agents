import SmallComplement
import DivisorBand
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement

def Possible (p d : ℕ) := p<d ∧ 1520417≤p*d ∧ d<1520417 ∧
    (p*(p+1)*d≤2257391423 ∨ (17*d<1520417 ∧ (17*p)*d≤2257391423))

theorem eliminate_pair {p d e b k x y : ℕ} (clear : ExcludesPrime (p*d)) (ep : e.Prime)
    (md : e%8=1) (big : 1520417≤p*d) (val : b=(p*d)*e) (cap : b≤3274878739)
    (xp : 0<x) (xy : x<y) (yp : y≤H) (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2)
    (limit : x^4+y^4<N) : False := by
  have bound : e≤4096 := by
    by_contra! bad
    have v:=Nat.mul_le_mul big (show 4097≤e by omega)
    omega
  exact clear e k x y ep md bound xp xy yp cop (val ▸ eq) limit

theorem possible_first {a c d : ℕ} (ac : a<c) (cd : c<d) (size : a*c*d≤2257391423)
    (large : 1520417≤a*d) (low : d<1520417) : Possible a d :=
  ⟨ac.trans cd,large,low,Or.inl ((Nat.mul_le_mul_right d (Nat.mul_le_mul_left a ac)).trans size)⟩

theorem possible_middle {a c d : ℕ} (amin : 17≤a) (cd : c<d) (size : a*c*d≤2257391423)
    (small : a*d<1520417) (large : 1520417≤c*d) : Possible c d := by
  refine ⟨cd,large,?_,Or.inr ⟨(Nat.mul_le_mul_right d amin).trans_lt small,?_⟩⟩
  · exact lt_of_le_of_lt (Nat.le_mul_of_pos_left d (by omega : 0<a)) small
  · exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_right c amin)).trans size

theorem possible_prime_bound {p d : ℕ} (sp : 17≤p) (inside : Possible p d) : p<11524 := by
  obtain ⟨pd,_,_,opt⟩:=inside
  have area : 17*p*p≤2257391423 := by
    have u:=Nat.mul_le_mul_left (17*p) pd.le
    rcases opt with h|⟨_,h⟩
    · have v:=Nat.mul_le_mul_right d (Nat.mul_le_mul_left p (show 17≤p+1 by omega))
      rw [Nat.mul_comm p 17] at v
      exact u.trans (v.trans h)
    · exact u.trans h
  by_contra! big
  have v:=Nat.mul_le_mul (Nat.mul_le_mul_left 17 big) big
  omega
end PowerfulEuclid.PrimeFactorBound.SmallComplement

