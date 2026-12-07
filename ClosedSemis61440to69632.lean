import FourSheetRow61440
import FourSheetRow62464
import FourSheetRow63488
import FourSheetRow64512
import FourSheetRow65536
import FourSheetRow66560
import FourSheetRow67584
import FourSheetRow68608
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed61440to69632 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:61440≤d) (dr:d<69632) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du62464 : d<62464
  · exact PrimeFactorBound.ShortPairs.fourSheetRow61440 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du63488 : d<63488
  · exact PrimeFactorBound.ShortPairs.fourSheetRow62464 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du64512 : d<64512
  · exact PrimeFactorBound.ShortPairs.fourSheetRow63488 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du65536 : d<65536
  · exact PrimeFactorBound.ShortPairs.fourSheetRow64512 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du66560 : d<66560
  · exact PrimeFactorBound.ShortPairs.fourSheetRow65536 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du67584 : d<67584
  · exact PrimeFactorBound.ShortPairs.fourSheetRow66560 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du68608 : d<68608
  · exact PrimeFactorBound.ShortPairs.fourSheetRow67584 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow68608 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
