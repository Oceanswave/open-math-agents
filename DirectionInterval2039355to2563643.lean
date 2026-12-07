import FastQuartic2039355x65536
import FastQuartic2104891x65536
import FastQuartic2170427x65536
import FastQuartic2235963x65536
import FastQuartic2301499x65536
import FastQuartic2367035x65536
import FastQuartic2432571x65536
import FastQuartic2498107x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint2039355to2170427 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<17363417) : Excludes 3274878739 p := by
  by_cases h : p<16839129
  · exact Direction.fastFrom2039355 pr md lo h
  · exact Direction.fastFrom2104891 pr md (by omega) hi
private theorem joint2170427to2301499 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 17363417≤p) (hi : p<18411993) : Excludes 3274878739 p := by
  by_cases h : p<17887705
  · exact Direction.fastFrom2170427 pr md lo h
  · exact Direction.fastFrom2235963 pr md (by omega) hi
private theorem joint2039355to2301499 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<18411993) : Excludes 3274878739 p := by
  by_cases h : p<17363417
  · exact joint2039355to2170427 pr md lo h
  · exact joint2170427to2301499 pr md (by omega) hi
private theorem joint2301499to2432571 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 18411993≤p) (hi : p<19460569) : Excludes 3274878739 p := by
  by_cases h : p<18936281
  · exact Direction.fastFrom2301499 pr md lo h
  · exact Direction.fastFrom2367035 pr md (by omega) hi
private theorem joint2432571to2563643 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 19460569≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<19984857
  · exact Direction.fastFrom2432571 pr md lo h
  · exact Direction.fastFrom2498107 pr md (by omega) hi
private theorem joint2301499to2563643 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 18411993≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<19460569
  · exact joint2301499to2432571 pr md lo h
  · exact joint2432571to2563643 pr md (by omega) hi
theorem covers2039355to2563643 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 16314841≤p) (hi : p<20509145) : Excludes 3274878739 p := by
  by_cases h : p<18411993
  · exact joint2039355to2301499 pr md lo h
  · exact joint2301499to2563643 pr md (by omega) hi
#print axioms covers2039355to2563643
end PowerfulEuclid.PrimeFactorBound
