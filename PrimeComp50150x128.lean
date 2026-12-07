import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [52212767876175352, 25920438552297222, 3, 5, 7, 3, 307, 149, 3, 29, 23, 3, 13, 5, 3, 4675255649831376, 21361952589165486, 3, 5, 17, 3, 53, 59, 3, 48064372546520221, 7, 3, 45117704992432061, 5, 3, 61, 157, 3, 5, 47401933290178658, 3, 11, 179, 3, 7, 47, 3, 193039435745165, 5, 3, 37, 7, 3, 5, 64607224578615487, 3, 13, 269, 3, 193, 19, 3, 89, 5, 3, 7, 825941515114148, 3, 5, 13, 3, 31, 7, 3, 11, 17, 3, 131, 5, 3, 443, 60517844406885773, 3, 5, 23, 3, 7, 37, 3, 79, 479, 3, 17, 5, 3, 13, 11, 3, 5, 53060482291252974, 3, 29, 31, 3, 22823320899580855, 181, 3, 7, 5, 3, 337, 19844607060927370, 3, 5, 7, 3, 43694994951850719, 19, 3, 151, 163, 3, 21331118260772757, 5, 3, 397, 17, 3, 5, 11, 3, 127, 53]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 50150 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp50150 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 401201≤d) (hi : d<402225) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<50150+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
