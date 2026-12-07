import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [32071867838972124, 48864933830854619, 3, 397, 5, 3, 547, 17, 3, 5, 13, 3, 19380956598148405, 5542739466969442, 3, 19, 7, 3, 47, 5, 3, 30302423942146536, 503, 3, 5, 32691399314362111, 3, 11, 51187958122990854, 3, 7, 101, 3, 157, 5, 3, 13, 7, 3, 5, 137, 3, 89, 29, 3, 167, 199, 3, 43803833009946167, 5, 3, 7, 11623691448981406, 3, 5, 103, 3, 31959261867571777, 7, 3, 11, 52096020886041003, 3, 43, 5, 3, 83, 39190807425171926, 3, 5, 61, 3, 7, 28112956311151404, 3, 13, 293, 3, 7057752100706872, 5, 3, 31, 11, 3, 5, 23, 3, 263, 13, 3, 241, 19, 3, 7, 5, 3, 39785486457116528, 37, 3, 5, 7, 3, 113, 317, 3, 107, 43, 3, 23, 5, 3, 10191451054965602, 31, 3, 5, 11, 3, 181, 197, 3, 239, 7, 3, 6443673670760339, 5, 3, 11, 13]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46694 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46694 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 373553≤d) (hi : d<374577) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46694+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
