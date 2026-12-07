import TightBand953x120
import TightBand953x134
import TightBand953x148
import TightBand953x162
import TightBand953x176
import TightBand953x190
namespace PowerfulEuclid.PrimeFactorBound.TightTriple
open PowerfulEuclid.Three
theorem middle_rule953 {a d : ℕ} (ac : a<953) (cd : 953<d) (ap : a.Prime) (am : a%8=1) (dp : d.Prime) (dm : d%8=1) (small : 953*d<1520417) (big : 4578170<a*953*d) (mod : (a*953*d)%16=1) : Excludes (a*953*d) (a*953*d) := by
  have low : 961≤d := by
    omega
  by_cases h120 : d<1073
  · exact rule953x120 ac ap am dp dm (by omega) h120 big mod
  by_cases h134 : d<1185
  · exact rule953x134 ac ap am dp dm (by omega) h134 big mod
  by_cases h148 : d<1297
  · exact rule953x148 ac ap am dp dm (by omega) h148 big mod
  by_cases h162 : d<1409
  · exact rule953x162 ac ap am dp dm (by omega) h162 big mod
  by_cases h176 : d<1521
  · exact rule953x176 ac ap am dp dm (by omega) h176 big mod
  exact rule953x190 ac ap am dp dm (by omega) (by omega) big mod
end PowerfulEuclid.PrimeFactorBound.TightTriple
