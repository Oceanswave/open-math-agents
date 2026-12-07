import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [17, 7, 3, 5, 11, 3, 30115860389478637, 34080785723305605, 3, 23, 14968287809854849, 3, 67, 5, 3, 7, 44687655482179666, 3, 5, 19, 3, 29, 7, 3, 32964031100910596, 41, 3, 59, 5, 3, 13, 31, 3, 5, 17, 3, 7, 11, 3, 46500394673531055, 48097640374345316, 3, 601, 5, 3, 53, 223, 3, 5, 48435925700724073, 3, 17, 14499537246677439, 3, 73, 23, 3, 7, 5, 3, 43, 107, 3, 5, 7, 3, 41, 563, 3, 13, 11, 3, 39075084632955305, 5, 3, 433, 19, 3, 5, 29, 3, 11, 13, 3, 47239592547905639, 7, 3, 48369415292336806, 5, 3, 281, 229, 3, 5, 34883443227742066, 3, 10382774547484387, 2618736157008503, 3, 7, 34274489296078303, 3, 17, 5, 3, 14018531646569627, 7, 3, 5, 19171833353159747, 3, 37, 101, 3, 11, 71, 3, 31343626504937634, 5, 3, 7, 13, 3, 5, 23, 3, 269, 7]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 46310 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp46310 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 370481≤d) (hi : d<371505) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<46310+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
