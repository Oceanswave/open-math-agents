import ComplementBand17x176595q256
import ComplementBand17x176851q256
import ComplementBand17x177107q256
import ComplementBand17x177363q256
import ComplementBand17x177619q256
import ComplementBand17x177875q256
import ComplementBand17x178131q256
import ComplementBand17x178387q256
import ComplementBand17x178643q256
import ComplementBand17x178899q256
import ComplementBand17x179155q256
import ComplementBand17x179411q256
import ComplementBand17x179667q256
import ComplementBand17x179923q256
import ComplementBand17x180179q256
import ComplementBand17x180435q256
import ComplementBand17x180691q256
import ComplementBand17x180947q256
import ComplementBand17x181203q256
import ComplementBand17x181459q256
import ComplementBand17x181715q256
import ComplementBand17x181971q256
import ComplementBand17x182227q256
import ComplementBand17x182483q256
import ComplementBand17x182739q256
import ComplementBand17x182995q256
import ComplementBand17x183251q256
import ComplementBand17x183507q256
import ComplementBand17x183763q256
import ComplementBand17x184019q256
import ComplementBand17x184275q256
import ComplementBand17x184531q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1478296 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1412761≤q) (hi : q<1478297) : ExcludesPrime (17*q) := by
  by_cases l1412761 : q<1414809
  · exact exclusion17x176595q256 prime mod (by omega) l1412761
  by_cases l1414809 : q<1416857
  · exact exclusion17x176851q256 prime mod (by omega) l1414809
  by_cases l1416857 : q<1418905
  · exact exclusion17x177107q256 prime mod (by omega) l1416857
  by_cases l1418905 : q<1420953
  · exact exclusion17x177363q256 prime mod (by omega) l1418905
  by_cases l1420953 : q<1423001
  · exact exclusion17x177619q256 prime mod (by omega) l1420953
  by_cases l1423001 : q<1425049
  · exact exclusion17x177875q256 prime mod (by omega) l1423001
  by_cases l1425049 : q<1427097
  · exact exclusion17x178131q256 prime mod (by omega) l1425049
  by_cases l1427097 : q<1429145
  · exact exclusion17x178387q256 prime mod (by omega) l1427097
  by_cases l1429145 : q<1431193
  · exact exclusion17x178643q256 prime mod (by omega) l1429145
  by_cases l1431193 : q<1433241
  · exact exclusion17x178899q256 prime mod (by omega) l1431193
  by_cases l1433241 : q<1435289
  · exact exclusion17x179155q256 prime mod (by omega) l1433241
  by_cases l1435289 : q<1437337
  · exact exclusion17x179411q256 prime mod (by omega) l1435289
  by_cases l1437337 : q<1439385
  · exact exclusion17x179667q256 prime mod (by omega) l1437337
  by_cases l1439385 : q<1441433
  · exact exclusion17x179923q256 prime mod (by omega) l1439385
  by_cases l1441433 : q<1443481
  · exact exclusion17x180179q256 prime mod (by omega) l1441433
  by_cases l1443481 : q<1445529
  · exact exclusion17x180435q256 prime mod (by omega) l1443481
  by_cases l1445529 : q<1447577
  · exact exclusion17x180691q256 prime mod (by omega) l1445529
  by_cases l1447577 : q<1449625
  · exact exclusion17x180947q256 prime mod (by omega) l1447577
  by_cases l1449625 : q<1451673
  · exact exclusion17x181203q256 prime mod (by omega) l1449625
  by_cases l1451673 : q<1453721
  · exact exclusion17x181459q256 prime mod (by omega) l1451673
  by_cases l1453721 : q<1455769
  · exact exclusion17x181715q256 prime mod (by omega) l1453721
  by_cases l1455769 : q<1457817
  · exact exclusion17x181971q256 prime mod (by omega) l1455769
  by_cases l1457817 : q<1459865
  · exact exclusion17x182227q256 prime mod (by omega) l1457817
  by_cases l1459865 : q<1461913
  · exact exclusion17x182483q256 prime mod (by omega) l1459865
  by_cases l1461913 : q<1463961
  · exact exclusion17x182739q256 prime mod (by omega) l1461913
  by_cases l1463961 : q<1466009
  · exact exclusion17x182995q256 prime mod (by omega) l1463961
  by_cases l1466009 : q<1468057
  · exact exclusion17x183251q256 prime mod (by omega) l1466009
  by_cases l1468057 : q<1470105
  · exact exclusion17x183507q256 prime mod (by omega) l1468057
  by_cases l1470105 : q<1472153
  · exact exclusion17x183763q256 prime mod (by omega) l1470105
  by_cases l1472153 : q<1474201
  · exact exclusion17x184019q256 prime mod (by omega) l1472153
  by_cases l1474201 : q<1476249
  · exact exclusion17x184275q256 prime mod (by omega) l1474201
  exact exclusion17x184531q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
