import ContinuantSieveBlock0000
import ContinuantSieveBlock0008
import ContinuantSieveBlock0016
import ContinuantSieveBlock0024
import ContinuantSieveBlock0032
import ContinuantSieveBlock0040
import ContinuantSieveBlock0048
import ContinuantSieveBlock0056
import ContinuantSieveBlock0064
import ContinuantSieveBlock0072
import ContinuantSieveBlock0080
import ContinuantSieveBlock0088
import ContinuantSieveBlock0096
import ContinuantSieveBlock0104
import ContinuantSieveBlock0112
import ContinuantSieveBlock0120
import ContinuantSieveBlock0128
import ContinuantSieveBlock0136
import ContinuantSieveBlock0144
import ContinuantSieveBlock0152
import ContinuantSieveBlock0160
import ContinuantSieveBlock0168
import ContinuantSieveBlock0176
import ContinuantSieveBlock0184
import ContinuantSieveBlock0192
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
theorem sieveThrough197 (m:ℕ) (hm:m < 197):slicePass sieveCap m=true:=by
  have lo:0 ≤ m:=Nat.zero_le _
  by_cases hi:m < 8
  · exact block_sound sieveBlock0000 lo (by omega)
  have lo:8 ≤ m:=by omega
  clear hi
  by_cases hi:m < 16
  · exact block_sound sieveBlock0008 lo (by omega)
  have lo:16 ≤ m:=by omega
  clear hi
  by_cases hi:m < 24
  · exact block_sound sieveBlock0016 lo (by omega)
  have lo:24 ≤ m:=by omega
  clear hi
  by_cases hi:m < 32
  · exact block_sound sieveBlock0024 lo (by omega)
  have lo:32 ≤ m:=by omega
  clear hi
  by_cases hi:m < 40
  · exact block_sound sieveBlock0032 lo (by omega)
  have lo:40 ≤ m:=by omega
  clear hi
  by_cases hi:m < 48
  · exact block_sound sieveBlock0040 lo (by omega)
  have lo:48 ≤ m:=by omega
  clear hi
  by_cases hi:m < 56
  · exact block_sound sieveBlock0048 lo (by omega)
  have lo:56 ≤ m:=by omega
  clear hi
  by_cases hi:m < 64
  · exact block_sound sieveBlock0056 lo (by omega)
  have lo:64 ≤ m:=by omega
  clear hi
  by_cases hi:m < 72
  · exact block_sound sieveBlock0064 lo (by omega)
  have lo:72 ≤ m:=by omega
  clear hi
  by_cases hi:m < 80
  · exact block_sound sieveBlock0072 lo (by omega)
  have lo:80 ≤ m:=by omega
  clear hi
  by_cases hi:m < 88
  · exact block_sound sieveBlock0080 lo (by omega)
  have lo:88 ≤ m:=by omega
  clear hi
  by_cases hi:m < 96
  · exact block_sound sieveBlock0088 lo (by omega)
  have lo:96 ≤ m:=by omega
  clear hi
  by_cases hi:m < 104
  · exact block_sound sieveBlock0096 lo (by omega)
  have lo:104 ≤ m:=by omega
  clear hi
  by_cases hi:m < 112
  · exact block_sound sieveBlock0104 lo (by omega)
  have lo:112 ≤ m:=by omega
  clear hi
  by_cases hi:m < 120
  · exact block_sound sieveBlock0112 lo (by omega)
  have lo:120 ≤ m:=by omega
  clear hi
  by_cases hi:m < 128
  · exact block_sound sieveBlock0120 lo (by omega)
  have lo:128 ≤ m:=by omega
  clear hi
  by_cases hi:m < 136
  · exact block_sound sieveBlock0128 lo (by omega)
  have lo:136 ≤ m:=by omega
  clear hi
  by_cases hi:m < 144
  · exact block_sound sieveBlock0136 lo (by omega)
  have lo:144 ≤ m:=by omega
  clear hi
  by_cases hi:m < 152
  · exact block_sound sieveBlock0144 lo (by omega)
  have lo:152 ≤ m:=by omega
  clear hi
  by_cases hi:m < 160
  · exact block_sound sieveBlock0152 lo (by omega)
  have lo:160 ≤ m:=by omega
  clear hi
  by_cases hi:m < 168
  · exact block_sound sieveBlock0160 lo (by omega)
  have lo:168 ≤ m:=by omega
  clear hi
  by_cases hi:m < 176
  · exact block_sound sieveBlock0168 lo (by omega)
  have lo:176 ≤ m:=by omega
  clear hi
  by_cases hi:m < 184
  · exact block_sound sieveBlock0176 lo (by omega)
  have lo:184 ≤ m:=by omega
  clear hi
  by_cases hi:m < 192
  · exact block_sound sieveBlock0184 lo (by omega)
  have lo:192 ≤ m:=by omega
  clear hi
  exact block_sound sieveBlock0192 lo (by omega)
theorem oddPart197 {b h t r:ℕ} {s:Bool} (fl:floorBound (49/400)) (D:HistoryPacket b h s) (factor:qden b h=2^t*r) (odd:Odd r) : 100000000000000 < r:=
  odd_part_of_sieve fl D factor odd (by decide) (by decide) (fun _ => sieveThrough197 _)
#print axioms oddPart197
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
