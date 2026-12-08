import CrossComponentsMoment
import FastWordMoment
namespace FourthKernel.Moments
open PrimeFourthWide PrimeFourthWindows PrimeFourthBand PrimeFourthRows

theorem masked_moment_size (b:ℕ) (ss:List Shape) (base:ℕ→ℕ) (r:ℕ):
    marked b ss base r<2^b:=by
  unfold marked
  rw [Nat.shiftLeft_eq (1:ℕ),one_mul,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem checked_six {k n x h a b c:ℕ} (sz:x<2^n) (fit:n≤2^k) (cap:n<4294967295) (six:6≤k)
    (high:packedHigh n x=h) (u:stripeSum k n x 0 2=a) (v:stripeSum k n x 2 2=b) (w:stripeSum k n x 4 2=c):
    weightedPopulation k n x=64*h+(a+(b+c)):=by
  rw [←fast_moment_eq sz fit cap six,fastMoment,high,stripe_append k n x 0 2 4,stripe_append k n x 2 2 2]
  simpa only [u,v,w]

#print axioms checked_six
end FourthKernel.Moments

