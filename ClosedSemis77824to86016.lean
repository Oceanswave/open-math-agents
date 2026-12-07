import FourSheetRow77824
import FourSheetRow78848
import FourSheetRow79872
import FourSheetRow80896
import FourSheetRow81920
import FourSheetRow82944
import FourSheetRow83968
import FourSheetRow84992
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed77824to86016 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:77824≤d) (dr:d<86016) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du78848 : d<78848
  · exact PrimeFactorBound.ShortPairs.fourSheetRow77824 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du79872 : d<79872
  · exact PrimeFactorBound.ShortPairs.fourSheetRow78848 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du80896 : d<80896
  · exact PrimeFactorBound.ShortPairs.fourSheetRow79872 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du81920 : d<81920
  · exact PrimeFactorBound.ShortPairs.fourSheetRow80896 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du82944 : d<82944
  · exact PrimeFactorBound.ShortPairs.fourSheetRow81920 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du83968 : d<83968
  · exact PrimeFactorBound.ShortPairs.fourSheetRow82944 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du84992 : d<84992
  · exact PrimeFactorBound.ShortPairs.fourSheetRow83968 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow84992 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
