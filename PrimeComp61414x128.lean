import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 19, 99757171384222519, 3, 5, 52193612013973638, 3, 89, 79979427538639922, 3, 7, 701, 3, 6973621426512395, 5, 3, 23, 7, 3, 5, 19, 3, 101444271681946531, 17493613215758982, 3, 11, 17, 3, 88958959635944438, 5, 3, 7, 13, 3, 5, 96799882533852611, 3, 83, 7, 3, 47188947555026031, 257, 3, 17, 5, 3, 53, 11, 3, 5, 41, 3, 7, 74069851490698311, 3, 29, 47, 3, 11, 5, 3, 73, 23, 3, 5, 56062335577954694, 3, 149, 44656680156893662, 3, 69638431929876761, 13, 3, 7, 5, 3, 139, 17, 3, 5, 7, 3, 8798628945124074, 112986033062400884, 3, 23, 31, 3, 4711977746806781, 5, 3, 11, 43, 3, 5, 263, 3, 13, 163, 3, 61228773702871828, 7, 3, 37, 5, 3, 223, 463, 3, 5, 13, 3, 61, 11, 3, 7, 137, 3, 65026043689551383, 5, 3, 23680928527123383, 7, 3, 5, 311, 3, 233]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 61414 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp61414 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 491313≤d) (hi : d<492337) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<61414+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
