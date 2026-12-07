import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 33455605479731498, 11, 3, 5, 271, 3, 7, 21366945245614163, 3, 19, 10359396422510753, 3, 11, 5, 3, 7798165479308247, 17, 3, 5, 59, 3, 13, 23, 3, 541, 401, 3, 7, 5, 3, 4434715443829687, 2172308159154870, 3, 5, 7, 3, 31, 313, 3, 47, 37970493327401058, 3, 43, 5, 3, 11, 571, 3, 5, 27292719527073526, 3, 33584069667519378, 83, 3, 337, 7, 3, 349, 5, 3, 13, 131, 3, 5, 347, 3, 19, 11, 3, 7, 24591758421680669, 3, 42226927796785924, 5, 3, 22860011575090687, 7, 3, 5, 29, 3, 277, 37502919761465868, 3, 17, 19, 3, 24365911986681311, 5, 3, 7, 23, 3, 5, 40786150332743515, 3, 107, 7, 3, 13, 11, 3, 17306996301369577, 5, 3, 37997914727893532, 22581026929430966, 3, 5, 41, 3, 7, 13, 3, 23, 25192455681137242, 3, 43520619943228149, 5, 3, 20150403960386579, 487, 3, 5, 17369180651716982, 3, 317]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 44134 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp44134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 353073≤d) (hi : d<354097) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<44134+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
