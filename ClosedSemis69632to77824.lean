import FourSheetRow69632
import FourSheetRow70656
import FourSheetRow71680
import FourSheetRow72704
import FourSheetRow73728
import FourSheetRow74752
import FourSheetRow75776
import FourSheetRow76800
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed69632to77824 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:69632≤d) (dr:d<77824) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du70656 : d<70656
  · exact PrimeFactorBound.ShortPairs.fourSheetRow69632 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du71680 : d<71680
  · exact PrimeFactorBound.ShortPairs.fourSheetRow70656 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du72704 : d<72704
  · exact PrimeFactorBound.ShortPairs.fourSheetRow71680 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du73728 : d<73728
  · exact PrimeFactorBound.ShortPairs.fourSheetRow72704 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du74752 : d<74752
  · exact PrimeFactorBound.ShortPairs.fourSheetRow73728 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du75776 : d<75776
  · exact PrimeFactorBound.ShortPairs.fourSheetRow74752 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du76800 : d<76800
  · exact PrimeFactorBound.ShortPairs.fourSheetRow75776 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow76800 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
