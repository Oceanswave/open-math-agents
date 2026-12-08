import PrimitiveQuarticPairs
import MinimumRepresentation
open private PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase

def minimumDirection:ℕ:=liftedRoot p 272581753 1

theorem reconstruct_minimum_directions :
    roots=[minimumDirection,M-minimumDirection,minimumDirection^3%M,M-minimumDirection^3%M] ∧
    (first%M)=(minimumDirection*second)%M ∧ p∣272581753^4+1:=by
  decide +kernel


theorem minimum_prime_square_count : Nat.card (Root M)=4:=by
  exact prime_power_four_roots PowerfulEuclid.EqualityCase.prime338837713 (by decide +kernel) (by decide : 0<2)

#print axioms reconstruct_minimum_directions
#print axioms minimum_prime_square_count
end PowerfulEuclid.EqualityCase

