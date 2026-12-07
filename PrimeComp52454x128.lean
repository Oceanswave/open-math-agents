import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [233, 139, 3, 7, 5, 3, 23, 283, 3, 5, 7, 3, 19, 421, 3, 52755882177770391, 107, 3, 7521182876425914, 5, 3, 27857163983385228, 13, 3, 5, 29, 3, 17, 101, 3, 52288946128354412, 7, 3, 83, 5, 3, 52638793996225579, 66137875882966588, 3, 5, 699797806329328, 3, 11, 109, 3, 7, 70654180271658371, 3, 13, 5, 3, 9856122479779661, 7, 3, 5, 50806392369776707, 3, 199, 52234006995768287, 3, 179, 13, 3, 103, 5, 3, 7, 89, 3, 5, 41908880918593859, 3, 37, 7, 3, 11, 37111288676543695, 3, 17, 5, 3, 487, 157, 3, 5, 24110003185408800, 3, 7, 19, 3, 32698377136883641, 12413726355595354, 3, 163, 5, 3, 239, 11, 3, 5, 13, 3, 53, 40855696931360710, 3, 61, 30190872489612625, 3, 7, 5, 3, 56062979348692477, 17, 3, 5, 7, 3, 6418087353995747, 31, 3, 61106486202124920, 23, 3, 107, 5, 3, 13, 401]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 52454 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp52454 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 419633≤d) (hi : d<420657) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<52454+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
