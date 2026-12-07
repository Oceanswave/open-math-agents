import ComplementModuli
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private def data : List ℕ := [3, 41137835925236618, 257, 3, 53522897144526147, 7, 3, 157, 5, 3, 11, 40019945056271719, 3, 5, 17, 3, 46025162580036230, 35642801109728627, 3, 7, 523, 3, 41731957735462779, 5, 3, 40422690242917977, 7, 3, 5, 19, 3, 17, 11, 3, 29, 27486284123897967, 3, 64108298689233164, 5, 3, 7, 23, 3, 5, 73, 3, 27323493622220124, 7, 3, 42742074186282765, 51597244985116464, 3, 139, 5, 3, 223, 347, 3, 5, 173, 3, 7, 66618036721310950, 3, 23, 11, 3, 19, 5, 3, 18872128579685406, 13, 3, 5, 45829651303216322, 3, 11, 107, 3, 41890477445296076, 47746630064597899, 3, 7, 5, 3, 263, 19, 3, 5, 7, 3, 349, 29, 3, 62346294519554185, 58626162672117450, 3, 13, 5, 3, 43, 60562231916378804, 3, 5, 40718504435892163, 3, 8073184924053308, 71, 3, 11, 7, 3, 41, 5, 3, 467, 17, 3, 5, 31, 3, 29, 317, 3, 7, 193, 3, 14763104232019573]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
private theorem run : band mod8192 51430 data=true := by decide +kernel
set_option maxRecDepth 60000 in
theorem primeComp51430 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 411441≤d) (hi : d<412465) : ExcludesThrough 8192 d := by
  apply from_band sf8192 (fun _ => holds8192) run pr mod (by omega)
  change d/8<51430+128
  omega
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
