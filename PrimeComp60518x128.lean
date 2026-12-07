import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 49807425980556462, 3, 7, 17, 3, 80893048358805237, 19785368755551437, 3, 439, 5, 3, 47, 89, 3, 5, 163, 3, 13, 11, 3, 17, 97, 3, 7, 5, 3, 54853579685457351, 16891609341825554, 3, 5, 7, 3, 103, 109446934094904774, 3, 71, 37, 3, 93973899378397803, 5, 3, 19, 84437076203901638, 3, 5, 661, 3, 499, 181, 3, 179, 7, 3, 32250842925984327, 5, 3, 13, 98527037600817866, 3, 5, 19, 3, 11, 113, 3, 7, 251, 3, 149, 5, 3, 17, 7, 3, 5, 307, 3, 54190496568425708, 87603796966170002, 3, 29, 167, 3, 23, 5, 3, 7, 311, 3, 5, 233, 3, 61, 7, 3, 11, 59, 3, 19, 5, 3, 89, 83, 3, 5, 17, 3, 7, 13, 3, 37, 89650581254596206, 3, 31, 5, 3, 65389881631427971, 11, 3, 5, 73866629270341257, 3, 17, 84135709842861447, 3, 41, 38337257326220560]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 60518 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp60518 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 484145≤d) (hi : d<485169) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<60518+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
