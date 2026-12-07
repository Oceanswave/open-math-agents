import FourSheetRow94208
import FourSheetRow95232
import FourSheetRow96256
import FourSheetRow97280
import FourSheetRow98304
import FourSheetRow99328
import FourSheetRow100352
import FourSheetRow101376
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed94208to102400 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:94208≤d) (dr:d<102400) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du95232 : d<95232
  · exact PrimeFactorBound.ShortPairs.fourSheetRow94208 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du96256 : d<96256
  · exact PrimeFactorBound.ShortPairs.fourSheetRow95232 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du97280 : d<97280
  · exact PrimeFactorBound.ShortPairs.fourSheetRow96256 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du98304 : d<98304
  · exact PrimeFactorBound.ShortPairs.fourSheetRow97280 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du99328 : d<99328
  · exact PrimeFactorBound.ShortPairs.fourSheetRow98304 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du100352 : d<100352
  · exact PrimeFactorBound.ShortPairs.fourSheetRow99328 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du101376 : d<101376
  · exact PrimeFactorBound.ShortPairs.fourSheetRow100352 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow101376 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
