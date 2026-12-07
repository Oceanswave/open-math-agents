import FourSheetRow167936
import FourSheetRow168960
import FourSheetRow169984
import FourSheetRow171008
import FourSheetRow172032
import FourSheetRow173056
import FourSheetRow174080
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed167936to175104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:167936≤d) (dr:d<175104) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du168960 : d<168960
  · exact PrimeFactorBound.ShortPairs.fourSheetRow167936 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du169984 : d<169984
  · exact PrimeFactorBound.ShortPairs.fourSheetRow168960 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du171008 : d<171008
  · exact PrimeFactorBound.ShortPairs.fourSheetRow169984 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du172032 : d<172032
  · exact PrimeFactorBound.ShortPairs.fourSheetRow171008 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du173056 : d<173056
  · exact PrimeFactorBound.ShortPairs.fourSheetRow172032 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du174080 : d<174080
  · exact PrimeFactorBound.ShortPairs.fourSheetRow173056 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow174080 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
