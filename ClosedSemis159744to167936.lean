import FourSheetRow159744
import FourSheetRow160768
import FourSheetRow161792
import FourSheetRow162816
import FourSheetRow163840
import FourSheetRow164864
import FourSheetRow165888
import FourSheetRow166912
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed159744to167936 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:159744≤d) (dr:d<167936) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du160768 : d<160768
  · exact PrimeFactorBound.ShortPairs.fourSheetRow159744 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du161792 : d<161792
  · exact PrimeFactorBound.ShortPairs.fourSheetRow160768 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du162816 : d<162816
  · exact PrimeFactorBound.ShortPairs.fourSheetRow161792 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du163840 : d<163840
  · exact PrimeFactorBound.ShortPairs.fourSheetRow162816 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du164864 : d<164864
  · exact PrimeFactorBound.ShortPairs.fourSheetRow163840 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du165888 : d<165888
  · exact PrimeFactorBound.ShortPairs.fourSheetRow164864 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du166912 : d<166912
  · exact PrimeFactorBound.ShortPairs.fourSheetRow165888 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow166912 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
