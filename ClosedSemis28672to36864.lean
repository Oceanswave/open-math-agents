import FourSheetRow28672
import FourSheetRow29696
import FourSheetRow30720
import FourSheetRow31744
import FourSheetRow32768
import FourSheetRow33792
import FourSheetRow34816
import FourSheetRow35840
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed28672to36864 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:28672≤d) (dr:d<36864) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du29696 : d<29696
  · exact PrimeFactorBound.ShortPairs.fourSheetRow28672 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du30720 : d<30720
  · exact PrimeFactorBound.ShortPairs.fourSheetRow29696 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du31744 : d<31744
  · exact PrimeFactorBound.ShortPairs.fourSheetRow30720 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du32768 : d<32768
  · exact PrimeFactorBound.ShortPairs.fourSheetRow31744 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du33792 : d<33792
  · exact PrimeFactorBound.ShortPairs.fourSheetRow32768 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du34816 : d<34816
  · exact PrimeFactorBound.ShortPairs.fourSheetRow33792 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du35840 : d<35840
  · exact PrimeFactorBound.ShortPairs.fourSheetRow34816 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow35840 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
