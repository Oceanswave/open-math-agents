import FastQuartic1252923x65536
import FastQuartic1318459x65536
import FastQuartic1383995x65536
import FastQuartic1449531x65536
import FastQuartic1515067x65536
import FastQuartic1580603x65536
import FastQuartic1646139x65536
import FastQuartic1711675x65536
import FastQuartic1777211x65536
import FastQuartic1842747x65536
import FastQuartic1908283x65536
import FastQuartic1973819x65536
namespace PowerfulEuclid.PrimeFactorBound
private theorem joint1318459to1449531 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10547673≤p) (hi : p<11596249) : Excludes 3274878739 p := by
  by_cases h : p<11071961
  · exact Direction.fastFrom1318459 pr md lo h
  · exact Direction.fastFrom1383995 pr md (by omega) hi
private theorem joint1252923to1449531 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10023385≤p) (hi : p<11596249) : Excludes 3274878739 p := by
  by_cases h : p<10547673
  · exact Direction.fastFrom1252923 pr md lo h
  · exact joint1318459to1449531 pr md (by omega) hi
private theorem joint1515067to1646139 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 12120537≤p) (hi : p<13169113) : Excludes 3274878739 p := by
  by_cases h : p<12644825
  · exact Direction.fastFrom1515067 pr md lo h
  · exact Direction.fastFrom1580603 pr md (by omega) hi
private theorem joint1449531to1646139 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 11596249≤p) (hi : p<13169113) : Excludes 3274878739 p := by
  by_cases h : p<12120537
  · exact Direction.fastFrom1449531 pr md lo h
  · exact joint1515067to1646139 pr md (by omega) hi
private theorem joint1252923to1646139 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10023385≤p) (hi : p<13169113) : Excludes 3274878739 p := by
  by_cases h : p<11596249
  · exact joint1252923to1449531 pr md lo h
  · exact joint1449531to1646139 pr md (by omega) hi
private theorem joint1711675to1842747 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 13693401≤p) (hi : p<14741977) : Excludes 3274878739 p := by
  by_cases h : p<14217689
  · exact Direction.fastFrom1711675 pr md lo h
  · exact Direction.fastFrom1777211 pr md (by omega) hi
private theorem joint1646139to1842747 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 13169113≤p) (hi : p<14741977) : Excludes 3274878739 p := by
  by_cases h : p<13693401
  · exact Direction.fastFrom1646139 pr md lo h
  · exact joint1711675to1842747 pr md (by omega) hi
private theorem joint1908283to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 15266265≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<15790553
  · exact Direction.fastFrom1908283 pr md lo h
  · exact Direction.fastFrom1973819 pr md (by omega) hi
private theorem joint1842747to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 14741977≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<15266265
  · exact Direction.fastFrom1842747 pr md lo h
  · exact joint1908283to2039355 pr md (by omega) hi
private theorem joint1646139to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 13169113≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<14741977
  · exact joint1646139to1842747 pr md lo h
  · exact joint1842747to2039355 pr md (by omega) hi
theorem covers1252923to2039355 {p : ℕ} (pr : p.Prime) (md : p%8=1) (lo : 10023385≤p) (hi : p<16314841) : Excludes 3274878739 p := by
  by_cases h : p<13169113
  · exact joint1252923to1646139 pr md lo h
  · exact joint1646139to2039355 pr md (by omega) hi
#print axioms covers1252923to2039355
end PowerfulEuclid.PrimeFactorBound
