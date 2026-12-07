import FourSheetRow102400
import FourSheetRow103424
import FourSheetRow104448
import FourSheetRow105472
import FourSheetRow106496
import FourSheetRow107520
import FourSheetRow108544
import FourSheetRow109568
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed102400to110592 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:102400≤d) (dr:d<110592) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du103424 : d<103424
  · exact PrimeFactorBound.ShortPairs.fourSheetRow102400 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du104448 : d<104448
  · exact PrimeFactorBound.ShortPairs.fourSheetRow103424 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du105472 : d<105472
  · exact PrimeFactorBound.ShortPairs.fourSheetRow104448 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du106496 : d<106496
  · exact PrimeFactorBound.ShortPairs.fourSheetRow105472 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du107520 : d<107520
  · exact PrimeFactorBound.ShortPairs.fourSheetRow106496 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du108544 : d<108544
  · exact PrimeFactorBound.ShortPairs.fourSheetRow107520 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du109568 : d<109568
  · exact PrimeFactorBound.ShortPairs.fourSheetRow108544 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow109568 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
