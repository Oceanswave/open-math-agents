import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 23, 5, 3, 179, 7, 3, 5, 11316300281626680, 3, 17, 19, 3, 11, 251, 3, 16750148932854466, 5, 3, 7, 54916979794272605, 3, 5, 29, 3, 13, 7, 3, 13483719096292467, 227, 3, 223, 5, 3, 33482755253756391, 11, 3, 5, 13, 3, 7, 25139092761354621, 3, 53, 17, 3, 11, 5, 3, 19, 62834221543465909, 3, 5, 197, 3, 43089886208315653, 43, 3, 47, 11814696802052822, 3, 7, 5, 3, 13, 23178438869742497, 3, 5, 7, 3, 23, 353, 3, 14150262960134545, 127, 3, 89, 5, 3, 11, 83, 3, 5, 199, 3, 463, 37, 3, 191, 7, 3, 51719795541681839, 5, 3, 30416551036413703, 17, 3, 5, 24767093545988852, 3, 241, 11, 3, 7, 307, 3, 19, 5, 3, 67166397970917985, 7, 3, 5, 7300305338130310, 3, 659, 13, 3, 61765243526070635, 90418246627747203, 3, 269, 5, 3, 7, 19, 3, 5]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 56806 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp56806 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 454449≤d) (hi : d<455473) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<56806+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
