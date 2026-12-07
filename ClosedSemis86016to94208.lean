import FourSheetRow86016
import FourSheetRow87040
import FourSheetRow88064
import FourSheetRow89088
import FourSheetRow90112
import FourSheetRow91136
import FourSheetRow92160
import FourSheetRow93184
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed86016to94208 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:86016≤d) (dr:d<94208) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du87040 : d<87040
  · exact PrimeFactorBound.ShortPairs.fourSheetRow86016 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du88064 : d<88064
  · exact PrimeFactorBound.ShortPairs.fourSheetRow87040 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du89088 : d<89088
  · exact PrimeFactorBound.ShortPairs.fourSheetRow88064 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du90112 : d<90112
  · exact PrimeFactorBound.ShortPairs.fourSheetRow89088 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du91136 : d<91136
  · exact PrimeFactorBound.ShortPairs.fourSheetRow90112 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du92160 : d<92160
  · exact PrimeFactorBound.ShortPairs.fourSheetRow91136 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du93184 : d<93184
  · exact PrimeFactorBound.ShortPairs.fourSheetRow92160 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow93184 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
