import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 37, 3, 26091094594637997, 5, 3, 397, 11, 3, 5, 6748314629966464, 3, 7, 191, 3, 3061567625727916, 89, 3, 11, 5, 3, 523, 23995603210395821, 3, 5, 10684686777117004, 3, 41, 199, 3, 13, 29, 3, 7, 5, 3, 26732313723106140, 3959247738124573, 3, 5, 7, 3, 17627483322084428, 13, 3, 277, 4030275108101774, 3, 71, 5, 3, 11, 19, 3, 5, 7271322636315147, 3, 16988533116829473, 487, 3, 29, 7, 3, 22307134410485820]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38354 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38354 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 306833≤d) (hi : d<307345) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38354+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
