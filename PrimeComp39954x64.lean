import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [83, 3, 11, 13, 3, 21440993387356232, 30529262964134956, 3, 7, 5, 3, 59, 26502027837956605, 3, 5, 7, 3, 23, 89, 3, 199, 193, 3, 31490380814564336, 5, 3, 29, 22357734453651207, 3, 5, 179, 3, 17, 9341308431430996, 3, 11, 7, 3, 5339548327264042, 5, 3, 53, 13, 3, 5, 15808250823464367, 3, 7799116582793713, 19, 3, 7, 18555706282187078, 3, 4933972896903284, 5, 3, 4864496596013550, 7, 3, 5, 4306550467339052, 3, 113, 23]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 39954 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp39954 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 319633≤d) (hi : d<320145) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<39954+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
