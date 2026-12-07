import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [19, 5, 3, 191, 7, 3, 5, 71, 3, 11, 419, 3, 2593948979011911, 239, 3, 311, 5, 3, 7, 19, 3, 5, 23, 3, 13, 7, 3, 181, 17, 3, 17966730666789862, 5, 3, 13929949610610155, 39739933643111878, 3, 5, 13, 3, 7, 31, 3, 11, 108233363207035639, 3, 17, 5, 3, 79878945220077393, 283, 3, 5, 569, 3, 90467361656590413, 94355471657056250, 3, 19, 37850866276876839, 3, 7, 5, 3, 13, 11, 3, 5, 7, 3, 16236595020270687, 41, 3, 98000296629778920, 641, 3, 11, 5, 3, 71, 17, 3, 5, 40113641023178620, 3, 109626298824591700, 44816362544693901, 3, 397, 7, 3, 409, 5, 3, 67, 197, 3, 5, 11, 3, 36710358772412716, 401, 3, 7, 29, 3, 104557379947133695, 5, 3, 11, 7, 3, 5, 157, 3, 19, 13, 3, 70182035467197622, 58301305113016603, 3, 521, 5, 3, 7, 17235443123207054, 3, 5, 33464478105484905]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60902 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 487217≤d) (hi : d<488241) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60902+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
