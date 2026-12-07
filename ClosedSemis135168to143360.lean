import FourSheetRow135168
import FourSheetRow136192
import FourSheetRow137216
import FourSheetRow138240
import FourSheetRow139264
import FourSheetRow140288
import FourSheetRow141312
import FourSheetRow142336
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed135168to143360 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:135168≤d) (dr:d<143360) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du136192 : d<136192
  · exact PrimeFactorBound.ShortPairs.fourSheetRow135168 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du137216 : d<137216
  · exact PrimeFactorBound.ShortPairs.fourSheetRow136192 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du138240 : d<138240
  · exact PrimeFactorBound.ShortPairs.fourSheetRow137216 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du139264 : d<139264
  · exact PrimeFactorBound.ShortPairs.fourSheetRow138240 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du140288 : d<140288
  · exact PrimeFactorBound.ShortPairs.fourSheetRow139264 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du141312 : d<141312
  · exact PrimeFactorBound.ShortPairs.fourSheetRow140288 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du142336 : d<142336
  · exact PrimeFactorBound.ShortPairs.fourSheetRow141312 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow142336 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
