import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [29232099472392329, 5, 3, 17, 199, 3, 5, 29244234373247180, 3, 307, 30331570237180384, 3, 29881122568254647, 7, 3, 281, 5, 3, 13, 73, 3, 5, 783527269298590, 3, 11, 34690808829474177, 3, 7, 37, 3, 193, 5, 3, 4454930322942722, 7, 3, 5, 17, 3, 353, 34848150437235492, 3, 47, 67, 3, 347, 5, 3, 7, 569, 3, 5, 42922025951559459, 3, 17, 7, 3, 11, 32415995800374998, 3, 97, 5, 3, 61, 23, 3, 5, 35823814303037756, 3, 7, 13, 3, 101, 26249692730160839, 3, 10724957298840278, 5, 3, 29780459045553375, 11, 3, 5, 4767716668670413, 3, 19, 36483065897351361, 3, 23, 17, 3, 7, 5, 3, 29, 7927585069866252, 3, 5, 7, 3, 31063087064369361, 45738596516616278, 3, 37, 19, 3, 17, 5, 3, 45846672898217298, 13, 3, 5, 11, 3, 10877893629614328, 7652550755294782, 3, 31, 7, 3, 7788101811472363, 5, 3, 11, 53, 3, 5, 283]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45542 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45542 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 364337≤d) (hi : d<365361) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45542+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
