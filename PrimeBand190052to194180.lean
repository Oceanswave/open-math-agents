import PrimeDiv190052x32
import PrimeDiv190084x256
import PrimeDiv190340x256
import PrimeDiv190596x256
import PrimeDiv190852x256
import PrimeDiv191108x256
import PrimeDiv191364x256
import PrimeDiv191620x256
import PrimeDiv191876x256
import PrimeDiv192132x256
import PrimeDiv192388x256
import PrimeDiv192644x256
import PrimeDiv192900x256
import PrimeDiv193156x256
import PrimeDiv193412x256
import PrimeDiv193668x256
import PrimeDiv193924x256

namespace PowerfulEuclid.PrimeFactorBound
theorem range1520417to1522721 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1520417≤p) (hi : p<1522721) : Excludes 5687575723 p := by
  by_cases h : p<1520673
  · exact excludes190052 prime mod lo h
  · exact excludes190084 prime mod (by omega) hi
theorem range1522721to1526817 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1522721≤p) (hi : p<1526817) : Excludes 5687575723 p := by
  by_cases h : p<1524769
  · exact excludes190340 prime mod lo h
  · exact excludes190596 prime mod (by omega) hi
theorem range1520417to1526817 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1520417≤p) (hi : p<1526817) : Excludes 5687575723 p := by
  by_cases h : p<1522721
  · exact range1520417to1522721 prime mod lo h
  · exact range1522721to1526817 prime mod (by omega) hi
theorem range1526817to1530913 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1526817≤p) (hi : p<1530913) : Excludes 5687575723 p := by
  by_cases h : p<1528865
  · exact excludes190852 prime mod lo h
  · exact excludes191108 prime mod (by omega) hi
theorem range1530913to1535009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1530913≤p) (hi : p<1535009) : Excludes 5687575723 p := by
  by_cases h : p<1532961
  · exact excludes191364 prime mod lo h
  · exact excludes191620 prime mod (by omega) hi
theorem range1526817to1535009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1526817≤p) (hi : p<1535009) : Excludes 5687575723 p := by
  by_cases h : p<1530913
  · exact range1526817to1530913 prime mod lo h
  · exact range1530913to1535009 prime mod (by omega) hi
theorem range1520417to1535009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1520417≤p) (hi : p<1535009) : Excludes 5687575723 p := by
  by_cases h : p<1526817
  · exact range1520417to1526817 prime mod lo h
  · exact range1526817to1535009 prime mod (by omega) hi
theorem range1535009to1539105 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1535009≤p) (hi : p<1539105) : Excludes 5687575723 p := by
  by_cases h : p<1537057
  · exact excludes191876 prime mod lo h
  · exact excludes192132 prime mod (by omega) hi
theorem range1539105to1543201 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1539105≤p) (hi : p<1543201) : Excludes 5687575723 p := by
  by_cases h : p<1541153
  · exact excludes192388 prime mod lo h
  · exact excludes192644 prime mod (by omega) hi
theorem range1535009to1543201 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1535009≤p) (hi : p<1543201) : Excludes 5687575723 p := by
  by_cases h : p<1539105
  · exact range1535009to1539105 prime mod lo h
  · exact range1539105to1543201 prime mod (by omega) hi
theorem range1543201to1547297 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1543201≤p) (hi : p<1547297) : Excludes 5687575723 p := by
  by_cases h : p<1545249
  · exact excludes192900 prime mod lo h
  · exact excludes193156 prime mod (by omega) hi
theorem range1549345to1553441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1549345≤p) (hi : p<1553441) : Excludes 5687575723 p := by
  by_cases h : p<1551393
  · exact excludes193668 prime mod lo h
  · exact excludes193924 prime mod (by omega) hi
theorem range1547297to1553441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1547297≤p) (hi : p<1553441) : Excludes 5687575723 p := by
  by_cases h : p<1549345
  · exact excludes193412 prime mod lo h
  · exact range1549345to1553441 prime mod (by omega) hi
theorem range1543201to1553441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1543201≤p) (hi : p<1553441) : Excludes 5687575723 p := by
  by_cases h : p<1547297
  · exact range1543201to1547297 prime mod lo h
  · exact range1547297to1553441 prime mod (by omega) hi
theorem range1535009to1553441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1535009≤p) (hi : p<1553441) : Excludes 5687575723 p := by
  by_cases h : p<1543201
  · exact range1535009to1543201 prime mod lo h
  · exact range1543201to1553441 prime mod (by omega) hi
theorem range1520417to1553441 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 1520417≤p) (hi : p<1553441) : Excludes 5687575723 p := by
  by_cases h : p<1535009
  · exact range1520417to1535009 prime mod lo h
  · exact range1535009to1553441 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
