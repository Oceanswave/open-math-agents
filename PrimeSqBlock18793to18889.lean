import PrimeSquareBands
namespace PowerfulEuclid.Cube.Primitive
def values18793 : List ℕ := [199, 3, 22051387937465960, 311, 3, 7, 5, 3, 11, 13, 3, 5, 7, 3, 61, 1906970809615451, 3, 2672890415972029, 5026526929385692, 3, 241, 5, 3, 19564684905608671, 13616789268692067, 3, 5, 17, 3, 10274193846456942, 11, 3, 359, 7, 3, 13, 5, 3, 503, 59, 3, 5, 24454588094225995, 3, 17, 14799779091714074, 3, 7, 13, 3, 3389637631188819, 5, 3, 31, 7, 3, 5, 10131650910695597, 3, 107, 25329204435019488, 3, 14262470015430902, 11, 3, 53, 5, 3, 7, 18308974341746433, 3, 5, 20669333927779243, 3, 11, 7, 3, 23, 17, 3, 67, 5, 3, 79, 31, 3, 5, 13, 3, 7, 41, 3, 43, 449, 3, 17]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem audit18793 : primeBand 18793 values18793=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem primeSqFrom18793 {p : ℕ} (pr : p.Prime) (mod : p%16=1) (lo : 300689≤p) (hi : p<302225) : SquareGoal p := by
  apply primeBand_sound audit18793 pr mod (by omega)
  change p/16<18793+96
  omega
end PowerfulEuclid.Cube.Primitive
