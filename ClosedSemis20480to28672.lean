import SmallSemiHigh20480
import SmallSemiHigh20992
import SmallSemiHigh21504
import SmallSemiHigh22016
import FourSheetRow22528
import FourSheetRow23552
import FourSheetRow24576
import FourSheetRow25600
import FourSheetRow26624
import FourSheetRow27648
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed20480to28672 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:20480≤d) (dr:d<28672) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du20992 : d<20992
  · exact PrimeFactorBound.SmallSemiprime.high20480 ap am dp dm lt big shape (by omega) (by omega)
  by_cases du21504 : d<21504
  · exact PrimeFactorBound.SmallSemiprime.high20992 ap am dp dm lt big shape (by omega) (by omega)
  by_cases du22016 : d<22016
  · exact PrimeFactorBound.SmallSemiprime.high21504 ap am dp dm lt big shape (by omega) (by omega)
  by_cases du22528 : d<22528
  · exact PrimeFactorBound.SmallSemiprime.high22016 ap am dp dm lt big shape (by omega) (by omega)
  by_cases du23552 : d<23552
  · exact PrimeFactorBound.ShortPairs.fourSheetRow22528 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du24576 : d<24576
  · exact PrimeFactorBound.ShortPairs.fourSheetRow23552 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du25600 : d<25600
  · exact PrimeFactorBound.ShortPairs.fourSheetRow24576 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du26624 : d<26624
  · exact PrimeFactorBound.ShortPairs.fourSheetRow25600 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du27648 : d<27648
  · exact PrimeFactorBound.ShortPairs.fourSheetRow26624 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow27648 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
