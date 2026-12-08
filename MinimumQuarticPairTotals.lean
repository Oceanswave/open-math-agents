import AllQuarticCounts
open private PowerfulEuclid.EqualityCase.prime73993169 PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase

theorem unit_pair_mul {m n:ℕ} [NeZero m] [NeZero n] (co:m.Coprime n):
    Nat.card (UnitPair (m*n))=Nat.card (UnitPair m)*Nat.card (UnitPair n):=by
  rw [unit_pair_count,unit_pair_count,unit_pair_count,root_count_mul co,Nat.totient_mul co]
  ring

theorem local_primitive_number {p e:ℕ} (prime:p.Prime) (ep:0<e):
    Nat.card (UnitPair (p^e))=primitiveNumber p e:=by
  letI:NeZero (p^e):=⟨pow_ne_zero _ prime.ne_zero⟩
  rw [unit_pair_count,prime_power_root_number prime ep,Nat.totient_prime_pow prime ep];rfl

theorem minimum_all_pair_count:Nat.card (AllPair minimum)=1603168940339324679731844613730604611649:=by
  have p0:Nat.Prime 17:=by decide
  have c1:Nat.Coprime (17^3) (73993169^2):=by decide +kernel
  have c2:Nat.Coprime (17^3*73993169^2) (338837713^2):=by decide +kernel
  rw [show minimum=17^3*73993169^2*338837713^2 by decide +kernel,
    all_pair_mul c2,all_pair_mul c1,local_pair_number p0 3,
    local_pair_number PowerfulEuclid.EqualityCase.prime73993169 2,
    local_pair_number PowerfulEuclid.EqualityCase.prime338837713 2]
  decide +kernel

theorem minimum_primitive_pair_count:Nat.card (UnitPair minimum)=186022095127614102395563529843536822272:=by
  have p0:Nat.Prime 17:=by decide
  have c1:Nat.Coprime (17^3) (73993169^2):=by decide +kernel
  have c2:Nat.Coprime (17^3*73993169^2) (338837713^2):=by decide +kernel
  rw [show minimum=17^3*73993169^2*338837713^2 by decide +kernel,
    unit_pair_mul c2,unit_pair_mul c1,local_primitive_number (e:=3) p0 (by decide),
    local_primitive_number (e:=2) PowerfulEuclid.EqualityCase.prime73993169 (by decide),
    local_primitive_number (e:=2) PowerfulEuclid.EqualityCase.prime338837713 (by decide)]
  decide +kernel

#print axioms minimum_all_pair_count
#print axioms minimum_primitive_pair_count
end PowerfulEuclid.EqualityCase

