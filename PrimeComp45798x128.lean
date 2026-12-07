import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 7, 15478539231356651, 3, 5, 22680913033171222, 3, 59, 7, 3, 29, 79, 3, 42685049179530676, 5, 3, 44431383387656267, 19, 3, 5, 11, 3, 7, 103, 3, 28462662870705322, 53, 3, 197, 5, 3, 11, 127, 3, 5, 17, 3, 23, 4399841895673612, 3, 26245849657828285, 39163665694241397, 3, 7, 5, 3, 31, 13, 3, 5, 7, 3, 17, 11, 3, 19, 29715288896989869, 3, 71, 5, 3, 5699672058472002, 17084953091977731, 3, 5, 163, 3, 37, 29, 3, 20381182634442047, 7, 3, 13, 5, 3, 3516664539645123, 31, 3, 5, 48512842354021146, 3, 35817997641124952, 23, 3, 7, 11, 3, 27537583005822786, 5, 3, 14619705104671859, 7, 3, 5, 571, 3, 11, 43, 3, 131, 13580519725498156, 3, 17, 5, 3, 7, 181, 3, 5, 11130177551445568, 3, 13, 7, 3, 43939799654562018, 5979706272171286, 3, 101, 5, 3, 67, 19905260578605430, 3, 5, 13, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 45798 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp45798 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 366385≤d) (hi : d<367409) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<45798+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
