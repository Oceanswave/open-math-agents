import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [7, 13, 3, 38527426086625824, 5, 3, 144806452984886, 7, 3, 5, 11, 3, 71, 73, 3, 563, 56257231199023551, 3, 45344572956896400, 5, 3, 7, 35070041364479776, 3, 5, 17, 3, 13, 7, 3, 101, 57982745229128561, 3, 19, 5, 3, 131, 29, 3, 5, 13, 3, 7, 11, 3, 50605483303000954, 193, 3, 11612470119944301, 5, 3, 23, 19, 3, 5, 83, 3, 53803534324686667, 41, 3, 439, 48941437917462359, 3, 7, 5, 3, 13, 191, 3, 5, 7, 3, 47, 53, 3, 6697218034296959, 11, 3, 43, 5, 3, 36688277537189599, 16497245542387713, 3, 5, 317, 3, 11, 139, 3, 19, 7, 3, 17, 5, 3, 347, 23, 3, 5, 26123952838946031, 3, 61, 113, 3, 7, 2000459247515437, 3, 409, 5, 3, 107, 7, 3, 5, 349, 3, 10440613188775452, 13, 3, 11, 43, 3, 57634600977050679, 5, 3, 7, 17]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 48614 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp48614 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 388913≤d) (hi : d<389937) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<48614+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
