import FourSheetRow36864
import FourSheetRow37888
import FourSheetRow38912
import FourSheetRow39936
import FourSheetRow40960
import FourSheetRow41984
import FourSheetRow43008
import FourSheetRow44032
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed36864to45056 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:36864≤d) (dr:d<45056) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du37888 : d<37888
  · exact PrimeFactorBound.ShortPairs.fourSheetRow36864 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du38912 : d<38912
  · exact PrimeFactorBound.ShortPairs.fourSheetRow37888 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du39936 : d<39936
  · exact PrimeFactorBound.ShortPairs.fourSheetRow38912 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du40960 : d<40960
  · exact PrimeFactorBound.ShortPairs.fourSheetRow39936 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du41984 : d<41984
  · exact PrimeFactorBound.ShortPairs.fourSheetRow40960 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du43008 : d<43008
  · exact PrimeFactorBound.ShortPairs.fourSheetRow41984 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du44032 : d<44032
  · exact PrimeFactorBound.ShortPairs.fourSheetRow43008 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow44032 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
