import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 89, 3, 7, 31, 3, 103, 29, 3, 11, 5, 3, 19, 23, 3, 5, 37, 3, 523434100724650, 11317678929688153, 3, 12126445119618582, 17, 3, 7, 5, 3, 271, 13, 3, 5, 7, 3, 113, 43, 3, 23, 581693188703489, 3, 17, 5, 3, 11, 139, 3, 5, 20217240705816983, 3, 263, 2758972422155637, 3, 5360170130902485, 7, 3, 13, 5, 3, 17452363805019588, 10553835832226953, 3, 5, 149, 3, 11432907615392050]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 34898 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp34898 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 279185≤d) (hi : d<279697) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<34898+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
