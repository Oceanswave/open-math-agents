import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [5, 3, 37, 53, 3, 5, 36201928046716897, 3, 389, 11, 3, 73, 7, 3, 5583269635019305, 5, 3, 13, 41, 3, 5, 17, 3, 34347030204300497, 692823082754656, 3, 7, 83, 3, 50994416320801827, 5, 3, 38447307195154919, 7, 3, 5, 263, 3, 17, 23, 3, 59324053673632408, 11, 3, 239, 5, 3, 7, 21595313388440378, 3, 5, 31, 3, 11, 7, 3, 13, 29, 3, 41, 5, 3, 23, 223, 3, 5, 16074384406420664, 3, 7, 13, 3, 14303548858518449, 17, 3, 51137964820538516, 5, 3, 62400329221204572, 6432142661564332, 3, 5, 3132121276645940, 3, 311, 73, 3, 11, 199, 3, 7, 5, 3, 19, 20219317653627121, 3, 5, 7, 3, 103, 41062206709862560, 3, 67, 27471920179289387, 3, 383, 5, 3, 167, 11, 3, 5, 19, 3, 31, 619, 3, 60729674380332666, 7, 3, 11, 5, 3, 79, 17, 3, 5, 26074957192936373, 3]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 49638 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp49638 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 397105≤d) (hi : d<398129) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<49638+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
