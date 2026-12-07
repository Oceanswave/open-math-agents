import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 44266343928807566, 3, 31, 5, 3, 41, 569, 3, 5, 54901451353944589, 3, 72046132662558686, 29, 3, 41546470916269967, 11, 3, 7, 5, 3, 13, 113, 3, 5, 7, 3, 11, 17, 3, 1442296731876714, 31249540861725080, 3, 131, 5, 3, 7248281714687190, 53363828373743952, 3, 5, 283, 3, 29, 23, 3, 17, 7, 3, 52003426595708272, 5, 3, 22206046909702632, 14427310820661079, 3, 5, 32694902147685819, 3, 19, 163, 3, 7, 149, 3, 107, 5, 3, 23, 7, 3, 5, 66865355198895903, 3, 37, 13, 3, 491, 19, 3, 35371724330591943, 5, 3, 7, 11, 3, 5, 70276603488023661, 3, 61, 7, 3, 80445677727227142, 5779522085747143, 3, 11, 5, 3, 17, 52737216323989679, 3, 5, 29, 3, 7, 70039956276239000, 3, 587, 461, 3, 14282205083624882, 5, 3, 83, 13, 3, 5, 11, 3, 19261899013171254, 269, 3, 43, 397, 3, 7, 5, 3, 11]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 54118 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp54118 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 432945≤d) (hi : d<433969) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<54118+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
