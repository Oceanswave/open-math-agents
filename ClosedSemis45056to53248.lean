import FourSheetRow45056
import BoundSemiRow46080
import BoundSemiRow47104
import BoundSemiRow48128
import BoundSemiRow49152
import FourSheetRow50176
import FourSheetRow51200
import FourSheetRow52224
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed45056to53248 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:45056≤d) (dr:d<53248) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du46080 : d<46080
  · exact PrimeFactorBound.ShortPairs.fourSheetRow45056 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du47104 : d<47104
  · exact PrimeFactorBound.SmallSemiprime.row46080 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du48128 : d<48128
  · exact PrimeFactorBound.SmallSemiprime.row47104 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du49152 : d<49152
  · exact PrimeFactorBound.SmallSemiprime.row48128 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du50176 : d<50176
  · exact PrimeFactorBound.SmallSemiprime.row49152 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du51200 : d<51200
  · exact PrimeFactorBound.ShortPairs.fourSheetRow50176 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du52224 : d<52224
  · exact PrimeFactorBound.ShortPairs.fourSheetRow51200 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow52224 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
