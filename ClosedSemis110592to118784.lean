import FourSheetRow110592
import FourSheetRow111616
import FourSheetRow112640
import FourSheetRow113664
import FourSheetRow114688
import FourSheetRow115712
import FourSheetRow116736
import FourSheetRow117760
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed110592to118784 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:110592≤d) (dr:d<118784) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du111616 : d<111616
  · exact PrimeFactorBound.ShortPairs.fourSheetRow110592 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du112640 : d<112640
  · exact PrimeFactorBound.ShortPairs.fourSheetRow111616 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du113664 : d<113664
  · exact PrimeFactorBound.ShortPairs.fourSheetRow112640 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du114688 : d<114688
  · exact PrimeFactorBound.ShortPairs.fourSheetRow113664 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du115712 : d<115712
  · exact PrimeFactorBound.ShortPairs.fourSheetRow114688 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du116736 : d<116736
  · exact PrimeFactorBound.ShortPairs.fourSheetRow115712 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du117760 : d<117760
  · exact PrimeFactorBound.ShortPairs.fourSheetRow116736 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow117760 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
