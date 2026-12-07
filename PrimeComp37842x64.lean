import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [97, 3, 11, 277, 3, 31, 5, 3, 6926228603436651, 13, 3, 5, 20126575942789153, 3, 43, 19689397085657169, 3, 11354611485975006, 139, 3, 7, 5, 3, 22917456959175340, 11, 3, 5, 7, 3, 15031283058510006, 6361888852190109, 3, 19, 53, 3, 11, 5, 3, 67, 11865203214023513, 3, 5, 13542251163464281, 3, 19065616217034931, 21330719794540126, 3, 41, 7, 3, 29, 5, 3, 17, 73, 3, 5, 11, 3, 23, 21522717791490553, 3, 7, 71]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 37842 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp37842 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 302737≤d) (hi : d<303249) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<37842+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
