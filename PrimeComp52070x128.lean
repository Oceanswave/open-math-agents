import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [47, 61, 3, 5, 48942915389595841, 3, 31, 137, 3, 7, 373, 3, 37, 5, 3, 269, 7, 3, 5, 11, 3, 331, 23, 3, 149, 37145114721983408, 3, 431, 5, 3, 7, 97, 3, 5, 71819967098070413, 3, 59472510880231863, 7, 3, 14758487030932425, 72014015876430202, 3, 13, 5, 3, 23, 41, 3, 5, 37, 3, 7, 11, 3, 17, 13, 3, 15279563283166933, 5, 3, 79, 29, 3, 5, 193, 3, 50387096889368998, 29785023715651832, 3, 33777065624944398, 449, 3, 7, 5, 3, 34598983260741560, 50417214358787802, 3, 5, 7, 3, 13, 63412736471937009, 3, 223, 11, 3, 41, 5, 3, 29, 23, 3, 5, 13, 3, 11, 15551600130698345, 3, 31, 7, 3, 20777354595100197, 5, 3, 17, 71, 3, 5, 101, 3, 19, 32468125252120577, 3, 7, 53, 3, 131, 5, 3, 13, 7, 3, 5, 34264889503712875, 3, 211, 38070927112414490]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52070 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52070 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 416561≤d) (hi : d<417585) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52070+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
