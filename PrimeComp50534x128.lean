import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [23604948159513585, 109, 3, 461, 5, 3, 34003527945058430, 43, 3, 5, 107, 3, 7, 19, 3, 11, 79, 3, 13, 5, 3, 197, 22483798784957867, 3, 5, 601, 3, 43683354819488312, 60677121700023364, 3, 61438193654692289, 13, 3, 7, 5, 3, 137, 11, 3, 5, 7, 3, 401, 17, 3, 293, 167, 3, 11, 5, 3, 19, 499, 3, 5, 22767142496647011, 3, 13, 337, 3, 17, 7, 3, 23, 5, 3, 367, 317, 3, 5, 11, 3, 63727203205899136, 61, 3, 7, 67, 3, 181, 5, 3, 11, 7, 3, 5, 31, 3, 5687514107081312, 1629977630528935, 3, 173, 52740149426714437, 3, 43, 5, 3, 7, 23927191232269434, 3, 5, 59700852219608273, 3, 26309375549976200, 7, 3, 37, 41, 3, 19, 5, 3, 17, 97, 3, 5, 613, 3, 7, 29, 3, 311, 62933302049375095, 3, 127, 5, 3, 47, 19]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50534 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50534 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 404273≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50534+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
