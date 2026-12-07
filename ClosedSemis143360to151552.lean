import FourSheetRow143360
import FourSheetRow144384
import FourSheetRow145408
import FourSheetRow146432
import FourSheetRow147456
import FourSheetRow148480
import FourSheetRow149504
import FourSheetRow150528
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed143360to151552 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:143360≤d) (dr:d<151552) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du144384 : d<144384
  · exact PrimeFactorBound.ShortPairs.fourSheetRow143360 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du145408 : d<145408
  · exact PrimeFactorBound.ShortPairs.fourSheetRow144384 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du146432 : d<146432
  · exact PrimeFactorBound.ShortPairs.fourSheetRow145408 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du147456 : d<147456
  · exact PrimeFactorBound.ShortPairs.fourSheetRow146432 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du148480 : d<148480
  · exact PrimeFactorBound.ShortPairs.fourSheetRow147456 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du149504 : d<149504
  · exact PrimeFactorBound.ShortPairs.fourSheetRow148480 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du150528 : d<150528
  · exact PrimeFactorBound.ShortPairs.fourSheetRow149504 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow150528 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
