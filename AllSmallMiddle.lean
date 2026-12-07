import TightGroup0
import TightGroup16
import TightGroup32
import TightGroup48
import TightGroup64
import TightGroup80
import TightGroup96
import TightGroup112
import TightGroup128
import TightGroup144
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
theorem all_small_middle {a c d : ℕ} (ac : a<c) (cd : c<d) (ap : a.Prime) (am : a%8=1) (prime : c.Prime) (mod : c%8=1) (dp : d.Prime) (dm : d%8=1) (small : c*d<1520417) (big : 4578170<a*c*d) (shape : (a*c*d)%16=1) : Excludes (a*c*d) (a*c*d) := by
  have hi : c<1234 := by
    by_contra! large
    have mul:=Nat.mul_le_mul large (large.trans cd.le)
    omega
  by_cases cut0 : c/8<16
  · exact tightGroup0 ac cd ap am prime mod dp dm small big shape (by omega) cut0
  by_cases cut16 : c/8<32
  · exact tightGroup16 ac cd ap am prime mod dp dm small big shape (by omega) cut16
  by_cases cut32 : c/8<48
  · exact tightGroup32 ac cd ap am prime mod dp dm small big shape (by omega) cut32
  by_cases cut48 : c/8<64
  · exact tightGroup48 ac cd ap am prime mod dp dm small big shape (by omega) cut48
  by_cases cut64 : c/8<80
  · exact tightGroup64 ac cd ap am prime mod dp dm small big shape (by omega) cut64
  by_cases cut80 : c/8<96
  · exact tightGroup80 ac cd ap am prime mod dp dm small big shape (by omega) cut80
  by_cases cut96 : c/8<112
  · exact tightGroup96 ac cd ap am prime mod dp dm small big shape (by omega) cut96
  by_cases cut112 : c/8<128
  · exact tightGroup112 ac cd ap am prime mod dp dm small big shape (by omega) cut112
  by_cases cut128 : c/8<144
  · exact tightGroup128 ac cd ap am prime mod dp dm small big shape (by omega) cut128
  exact tightGroup144 ac cd ap am prime mod dp dm small big shape (by omega) (by omega)
end PowerfulEuclid.PrimeFactorBound.TightTriple
