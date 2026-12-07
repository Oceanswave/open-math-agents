import FourSheetRow118784
import FourSheetRow119808
import FourSheetRow120832
import FourSheetRow121856
import FourSheetRow122880
import FourSheetRow123904
import FourSheetRow124928
import FourSheetRow125952
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed118784to126976 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:118784≤d) (dr:d<126976) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du119808 : d<119808
  · exact PrimeFactorBound.ShortPairs.fourSheetRow118784 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du120832 : d<120832
  · exact PrimeFactorBound.ShortPairs.fourSheetRow119808 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du121856 : d<121856
  · exact PrimeFactorBound.ShortPairs.fourSheetRow120832 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du122880 : d<122880
  · exact PrimeFactorBound.ShortPairs.fourSheetRow121856 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du123904 : d<123904
  · exact PrimeFactorBound.ShortPairs.fourSheetRow122880 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du124928 : d<124928
  · exact PrimeFactorBound.ShortPairs.fourSheetRow123904 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du125952 : d<125952
  · exact PrimeFactorBound.ShortPairs.fourSheetRow124928 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow125952 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
