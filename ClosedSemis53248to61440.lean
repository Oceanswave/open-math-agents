import FourSheetRow53248
import FourSheetRow54272
import FourSheetRow55296
import FourSheetRow56320
import FourSheetRow57344
import FourSheetRow58368
import FourSheetRow59392
import FourSheetRow60416
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed53248to61440 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:53248≤d) (dr:d<61440) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du54272 : d<54272
  · exact PrimeFactorBound.ShortPairs.fourSheetRow53248 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du55296 : d<55296
  · exact PrimeFactorBound.ShortPairs.fourSheetRow54272 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du56320 : d<56320
  · exact PrimeFactorBound.ShortPairs.fourSheetRow55296 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du57344 : d<57344
  · exact PrimeFactorBound.ShortPairs.fourSheetRow56320 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du58368 : d<58368
  · exact PrimeFactorBound.ShortPairs.fourSheetRow57344 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du59392 : d<59392
  · exact PrimeFactorBound.ShortPairs.fourSheetRow58368 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du60416 : d<60416
  · exact PrimeFactorBound.ShortPairs.fourSheetRow59392 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact PrimeFactorBound.ShortPairs.fourSheetRow60416 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
