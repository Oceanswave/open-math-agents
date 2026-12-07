import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 2059567772345028, 7, 3, 5, 13, 3, 12727200634688653, 6957981151456401, 3, 12512156191563793, 31, 3, 29, 5, 3, 7, 17, 3, 5, 13260353745687609, 3, 53, 7, 3, 373, 11, 3, 19, 5, 3, 13, 1410021886093743, 3, 5, 37, 3, 7, 10325792691019197, 3, 10080441468178074, 759710882757114, 3, 431, 5, 3, 7991440266715356, 19, 3, 5, 8582113765684213, 3, 167, 16941066507452432, 3, 7772699709858207, 13324471745585141, 3, 7, 5, 3, 3654161732923883, 67]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 32658 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp32658 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 261265≤d) (hi : d<261777) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<32658+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
