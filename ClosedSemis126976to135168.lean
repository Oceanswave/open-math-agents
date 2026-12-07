import FourSheetRow126976
import FourSheetRow128000
import FourSheetRow129024
import FourSheetRow130048
import FourSheetRow131072
import FourSheetRow132096
import FourSheetRow133120
import FourSheetRow134144
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed126976to135168 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:126976≤d) (dr:d<135168) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du128000 : d<128000
  · exact PrimeFactorBound.ShortPairs.fourSheetRow126976 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du129024 : d<129024
  · exact PrimeFactorBound.ShortPairs.fourSheetRow128000 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du130048 : d<130048
  · exact PrimeFactorBound.ShortPairs.fourSheetRow129024 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du131072 : d<131072
  · exact PrimeFactorBound.ShortPairs.fourSheetRow130048 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du132096 : d<132096
  · exact PrimeFactorBound.ShortPairs.fourSheetRow131072 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du133120 : d<133120
  · exact PrimeFactorBound.ShortPairs.fourSheetRow132096 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du134144 : d<134144
  · exact PrimeFactorBound.ShortPairs.fourSheetRow133120 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow134144 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
