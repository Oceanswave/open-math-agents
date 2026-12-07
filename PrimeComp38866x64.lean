import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 11, 5, 3, 7, 9970906003980058, 3, 5, 353, 3, 21026196386250275, 7, 3, 17992899074133953, 13523874787364138, 3, 53, 5, 3, 67, 113, 3, 5, 11, 3, 7, 17949081214458781, 3, 2036396488499379, 61, 3, 23956323404286482, 5, 3, 11, 31, 3, 5, 13, 3, 409, 29, 3, 97, 37, 3, 7, 5, 3, 17, 29950346687565833, 3, 5, 7, 3, 103, 11, 3, 29780031765453520, 137, 3, 239, 5, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod16384 38866 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp38866 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 310929≤d) (hi : d<311441) : ExcludesThrough 16384 d := by
  apply from_band sf16384 (fun _ => holds16384) run pr mod (by omega)
  change d/8<38866+64
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
