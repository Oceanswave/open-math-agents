import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 263, 11, 3, 7, 5, 3, 7978342937278506, 23, 3, 5, 7, 3, 11, 57713984806614259, 3, 40885080765403687, 173, 3, 49054458673823381, 5, 3, 349, 13, 3, 5, 17, 3, 7274364606170980, 31, 3, 23, 7, 3, 31024962231591368, 5, 3, 38952482373349565, 38110656311496446, 3, 5, 67, 3, 17, 59, 3, 7, 353, 3, 13, 5, 3, 57030540266632922, 7, 3, 5, 10967771855278023, 3, 8010079106289251, 79, 3, 19, 13, 3, 53, 5, 3, 7, 11, 3, 5, 44820737796986578, 3, 6066211206378482, 7, 3, 43, 17, 3, 11, 5, 3, 181, 2075099054901134, 3, 5, 599, 3, 7, 3599404783744036, 3, 31, 331, 3, 17, 5, 3, 9115480956365524, 37, 3, 5, 11, 3, 59, 229, 3, 109, 34382748630881584, 3, 7, 5, 3, 11, 241, 3, 5, 7, 3, 19, 29, 3, 389, 31, 3, 4191249052326770, 5, 3, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48358 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<387889) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48358+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
