import ComplementBand17x184787q256
import ComplementBand17x185043q256
import ComplementBand17x185299q256
import ComplementBand17x185555q256
import ComplementBand17x185811q256
import ComplementBand17x186067q256
import ComplementBand17x186323q256
import ComplementBand17x186579q256
import ComplementBand17x186835q256
import ComplementBand17x187091q256
import ComplementBand17x187347q256
import ComplementBand17x187603q256
import ComplementBand17x187859q256
import ComplementBand17x188115q256
import ComplementBand17x188371q256
import ComplementBand17x188627q256
import ComplementBand17x188883q256
import ComplementBand17x189139q256
import ComplementBand17x189395q256
import ComplementBand17x189651q256
import ComplementBand17x189907q256
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to1520416 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1478297≤q) (hi : q<1520417) : ExcludesPrime (17*q) := by
  by_cases l1478297 : q<1480345
  · exact exclusion17x184787q256 prime mod (by omega) l1478297
  by_cases l1480345 : q<1482393
  · exact exclusion17x185043q256 prime mod (by omega) l1480345
  by_cases l1482393 : q<1484441
  · exact exclusion17x185299q256 prime mod (by omega) l1482393
  by_cases l1484441 : q<1486489
  · exact exclusion17x185555q256 prime mod (by omega) l1484441
  by_cases l1486489 : q<1488537
  · exact exclusion17x185811q256 prime mod (by omega) l1486489
  by_cases l1488537 : q<1490585
  · exact exclusion17x186067q256 prime mod (by omega) l1488537
  by_cases l1490585 : q<1492633
  · exact exclusion17x186323q256 prime mod (by omega) l1490585
  by_cases l1492633 : q<1494681
  · exact exclusion17x186579q256 prime mod (by omega) l1492633
  by_cases l1494681 : q<1496729
  · exact exclusion17x186835q256 prime mod (by omega) l1494681
  by_cases l1496729 : q<1498777
  · exact exclusion17x187091q256 prime mod (by omega) l1496729
  by_cases l1498777 : q<1500825
  · exact exclusion17x187347q256 prime mod (by omega) l1498777
  by_cases l1500825 : q<1502873
  · exact exclusion17x187603q256 prime mod (by omega) l1500825
  by_cases l1502873 : q<1504921
  · exact exclusion17x187859q256 prime mod (by omega) l1502873
  by_cases l1504921 : q<1506969
  · exact exclusion17x188115q256 prime mod (by omega) l1504921
  by_cases l1506969 : q<1509017
  · exact exclusion17x188371q256 prime mod (by omega) l1506969
  by_cases l1509017 : q<1511065
  · exact exclusion17x188627q256 prime mod (by omega) l1509017
  by_cases l1511065 : q<1513113
  · exact exclusion17x188883q256 prime mod (by omega) l1511065
  by_cases l1513113 : q<1515161
  · exact exclusion17x189139q256 prime mod (by omega) l1513113
  by_cases l1515161 : q<1517209
  · exact exclusion17x189395q256 prime mod (by omega) l1515161
  by_cases l1517209 : q<1519257
  · exact exclusion17x189651q256 prime mod (by omega) l1517209
  exact exclusion17x189907q256 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
