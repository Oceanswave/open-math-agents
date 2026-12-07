import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [199, 389, 3, 7, 22051387937465960, 3, 311, 5, 3, 12986173855846458, 7, 3, 5, 31, 3, 15814543066473507, 11, 3, 13, 59, 3, 11961067283382864, 5, 3, 7, 7463097773249486, 3, 5, 61, 3, 1906970809615451, 7, 3, 25020783686316721, 2672890415972029, 3, 5026526929385692, 5, 3, 23, 241, 3, 5, 461, 3, 7, 19564684905608671, 3, 13616789268692067, 11, 3, 211, 5, 3, 17, 43, 3, 5, 10274193846456942, 3, 11, 5753723079247184, 3, 173]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37586 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37586 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 300689≤d) (hi : d<301201) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37586+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
