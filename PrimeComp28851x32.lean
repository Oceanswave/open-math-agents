import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 3, 5, 1837540421827280, 3, 8879699710121887, 11, 3, 9880405565938552, 7, 3, 23, 5, 3, 53, 6777463168880364, 3, 5, 41, 3, 5892976823695370, 2802673805927238, 3, 7, 6310499809747453, 3, 7628921707709520, 5, 3, 7423950588445127, 7, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 28851 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp28851 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 230809≤d) (hi : d<231065) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<28851+32
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
