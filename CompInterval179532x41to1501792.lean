import ComplementBand41x179532q256
import ComplementBand41x179788q256
import ComplementBand41x180044q256
import ComplementBand41x180300q256
import ComplementBand41x180556q256
import ComplementBand41x180812q256
import ComplementBand41x181068q256
import ComplementBand41x181324q256
import ComplementBand41x181580q256
import ComplementBand41x181836q256
import ComplementBand41x182092q256
import ComplementBand41x182348q256
import ComplementBand41x182604q256
import ComplementBand41x182860q256
import ComplementBand41x183116q256
import ComplementBand41x183372q256
import ComplementBand41x183628q256
import ComplementBand41x183884q256
import ComplementBand41x184140q256
import ComplementBand41x184396q256
import ComplementBand41x184652q256
import ComplementBand41x184908q256
import ComplementBand41x185164q256
import ComplementBand41x185420q256
import ComplementBand41x185676q256
import ComplementBand41x185932q256
import ComplementBand41x186188q256
import ComplementBand41x186444q256
import ComplementBand41x186700q256
import ComplementBand41x186956q256
import ComplementBand41x187212q256
import ComplementBand41x187468q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to1501792 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1436257≤q) (hi : q<1501793) : ExcludesPrime (41*q) := by
  by_cases l1436257 : q<1438305
  · exact exclusion41x179532q256 prime mod (by omega) l1436257
  by_cases l1438305 : q<1440353
  · exact exclusion41x179788q256 prime mod (by omega) l1438305
  by_cases l1440353 : q<1442401
  · exact exclusion41x180044q256 prime mod (by omega) l1440353
  by_cases l1442401 : q<1444449
  · exact exclusion41x180300q256 prime mod (by omega) l1442401
  by_cases l1444449 : q<1446497
  · exact exclusion41x180556q256 prime mod (by omega) l1444449
  by_cases l1446497 : q<1448545
  · exact exclusion41x180812q256 prime mod (by omega) l1446497
  by_cases l1448545 : q<1450593
  · exact exclusion41x181068q256 prime mod (by omega) l1448545
  by_cases l1450593 : q<1452641
  · exact exclusion41x181324q256 prime mod (by omega) l1450593
  by_cases l1452641 : q<1454689
  · exact exclusion41x181580q256 prime mod (by omega) l1452641
  by_cases l1454689 : q<1456737
  · exact exclusion41x181836q256 prime mod (by omega) l1454689
  by_cases l1456737 : q<1458785
  · exact exclusion41x182092q256 prime mod (by omega) l1456737
  by_cases l1458785 : q<1460833
  · exact exclusion41x182348q256 prime mod (by omega) l1458785
  by_cases l1460833 : q<1462881
  · exact exclusion41x182604q256 prime mod (by omega) l1460833
  by_cases l1462881 : q<1464929
  · exact exclusion41x182860q256 prime mod (by omega) l1462881
  by_cases l1464929 : q<1466977
  · exact exclusion41x183116q256 prime mod (by omega) l1464929
  by_cases l1466977 : q<1469025
  · exact exclusion41x183372q256 prime mod (by omega) l1466977
  by_cases l1469025 : q<1471073
  · exact exclusion41x183628q256 prime mod (by omega) l1469025
  by_cases l1471073 : q<1473121
  · exact exclusion41x183884q256 prime mod (by omega) l1471073
  by_cases l1473121 : q<1475169
  · exact exclusion41x184140q256 prime mod (by omega) l1473121
  by_cases l1475169 : q<1477217
  · exact exclusion41x184396q256 prime mod (by omega) l1475169
  by_cases l1477217 : q<1479265
  · exact exclusion41x184652q256 prime mod (by omega) l1477217
  by_cases l1479265 : q<1481313
  · exact exclusion41x184908q256 prime mod (by omega) l1479265
  by_cases l1481313 : q<1483361
  · exact exclusion41x185164q256 prime mod (by omega) l1481313
  by_cases l1483361 : q<1485409
  · exact exclusion41x185420q256 prime mod (by omega) l1483361
  by_cases l1485409 : q<1487457
  · exact exclusion41x185676q256 prime mod (by omega) l1485409
  by_cases l1487457 : q<1489505
  · exact exclusion41x185932q256 prime mod (by omega) l1487457
  by_cases l1489505 : q<1491553
  · exact exclusion41x186188q256 prime mod (by omega) l1489505
  by_cases l1491553 : q<1493601
  · exact exclusion41x186444q256 prime mod (by omega) l1491553
  by_cases l1493601 : q<1495649
  · exact exclusion41x186700q256 prime mod (by omega) l1493601
  by_cases l1495649 : q<1497697
  · exact exclusion41x186956q256 prime mod (by omega) l1495649
  by_cases l1497697 : q<1499745
  · exact exclusion41x187212q256 prime mod (by omega) l1497697
  exact exclusion41x187468q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
