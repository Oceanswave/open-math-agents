import ClosedSemis20480to28672
import ClosedSemis28672to36864
import ClosedSemis36864to45056
import ClosedSemis45056to53248
import ClosedSemis53248to61440
import ClosedSemis61440to69632
import ClosedSemis69632to77824
import ClosedSemis77824to86016
import ClosedSemis86016to94208
import ClosedSemis94208to102400
import ClosedSemis102400to110592
import ClosedSemis110592to118784
import ClosedSemis118784to126976
import ClosedSemis126976to135168
import ClosedSemis135168to143360
import ClosedSemis143360to151552
import ClosedSemis151552to159744
import ClosedSemis159744to167936
import ClosedSemis167936to175104
namespace PowerfulEuclid
set_option maxRecDepth 20000 in
theorem semiClosed20480to175104 {a d:ℕ} (ap:a.Prime) (am:a%8=1) (dp:d.Prime) (dm:d%8=1) (lt:a<d) (big:1520417≤a*d) (shape:(a*d)%16=1) (cap:a*d≤1554494099) (dl:20480≤d) (dr:d<175104) : PrimeFactorBound.Excludes (a*d) (a*d):=by
  by_cases du28672 : d<28672
  · exact semiClosed20480to28672 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du36864 : d<36864
  · exact semiClosed28672to36864 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du45056 : d<45056
  · exact semiClosed36864to45056 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du53248 : d<53248
  · exact semiClosed45056to53248 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du61440 : d<61440
  · exact semiClosed53248to61440 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du69632 : d<69632
  · exact semiClosed61440to69632 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du77824 : d<77824
  · exact semiClosed69632to77824 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du86016 : d<86016
  · exact semiClosed77824to86016 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du94208 : d<94208
  · exact semiClosed86016to94208 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du102400 : d<102400
  · exact semiClosed94208to102400 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du110592 : d<110592
  · exact semiClosed102400to110592 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du118784 : d<118784
  · exact semiClosed110592to118784 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du126976 : d<126976
  · exact semiClosed118784to126976 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du135168 : d<135168
  · exact semiClosed126976to135168 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du143360 : d<143360
  · exact semiClosed135168to143360 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du151552 : d<151552
  · exact semiClosed143360to151552 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du159744 : d<159744
  · exact semiClosed151552to159744 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  by_cases du167936 : d<167936
  · exact semiClosed159744to167936 ap am dp dm lt big shape (by omega) (by omega) (by omega)
  exact semiClosed167936to175104 ap am dp dm lt big shape (by omega) (by omega) (by omega)
end PowerfulEuclid
