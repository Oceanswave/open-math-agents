import FourSheetRow151552
import FourSheetRow152576
import FourSheetRow153600
import FourSheetRow154624
import FourSheetRow155648
import FourSheetRow156672
import FourSheetRow157696
import FourSheetRow158720
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed151552to159744 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:151552≤d) (dr:d<159744) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du152576 : d<152576
  · exact PrimeFactorBound.ShortPairs.fourSheetRow151552 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du153600 : d<153600
  · exact PrimeFactorBound.ShortPairs.fourSheetRow152576 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du154624 : d<154624
  · exact PrimeFactorBound.ShortPairs.fourSheetRow153600 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du155648 : d<155648
  · exact PrimeFactorBound.ShortPairs.fourSheetRow154624 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du156672 : d<156672
  · exact PrimeFactorBound.ShortPairs.fourSheetRow155648 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du157696 : d<157696
  · exact PrimeFactorBound.ShortPairs.fourSheetRow156672 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du158720 : d<158720
  · exact PrimeFactorBound.ShortPairs.fourSheetRow157696 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow158720 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
