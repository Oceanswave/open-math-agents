import PrimeDiv587396x1024
import PrimeDiv588420x1024
import PrimeDiv589444x1024
import PrimeDiv590468x1024
import PrimeDiv591492x1024
import PrimeDiv592516x1024
import PrimeDiv593540x1024
import PrimeDiv594564x1024
import PrimeDiv595588x1024
import PrimeDiv596612x1024
import PrimeDiv597636x1024
import PrimeDiv598660x1024
import PrimeDiv599684x1024
import PrimeDiv600708x1024
import PrimeDiv601732x1024
import PrimeDiv602756x1024
import PrimeDiv603780x1024
import PrimeDiv604804x1024
import PrimeDiv605828x1024
import PrimeDiv606852x1024
import PrimeDiv607876x1024
import PrimeDiv608900x1024
import PrimeDiv609924x1024
import PrimeDiv610948x1024
import PrimeDiv611972x1024
import PrimeDiv612996x1024
import PrimeDiv614020x1024
import PrimeDiv615044x1024
import PrimeDiv616068x1024
import PrimeDiv617092x1024
import PrimeDiv618116x1024
import PrimeDiv619140x1024
import PrimeDiv620164x1024
import PrimeDiv621188x1024
import PrimeDiv622212x1024
import PrimeDiv623236x1024
import PrimeDiv624260x1024
import PrimeDiv625284x1024
import PrimeDiv626308x1024
import PrimeDiv627332x1024
import PrimeDiv628356x1024
import PrimeDiv629380x1024
import PrimeDiv630404x1024
import PrimeDiv631428x1024
import PrimeDiv632452x1024
import PrimeDiv633476x1024
import PrimeDiv634500x1024
import PrimeDiv635524x1024
import PrimeDiv636548x1024
import PrimeDiv637572x1024
import PrimeDiv638596x1024
import PrimeDiv639620x1024
import PrimeDiv640644x1024
import PrimeDiv641668x951

namespace PowerfulEuclid.PrimeFactorBound
theorem range4707361to4723745 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4707361≤p) (hi : p<4723745) : Excludes 5687575723 p := by
  by_cases h : p<4715553
  · exact excludes588420 prime mod lo h
  · exact excludes589444 prime mod (by omega) hi
theorem range4699169to4723745 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4699169≤p) (hi : p<4723745) : Excludes 5687575723 p := by
  by_cases h : p<4707361
  · exact excludes587396 prime mod lo h
  · exact range4707361to4723745 prime mod (by omega) hi
theorem range4731937to4748321 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4731937≤p) (hi : p<4748321) : Excludes 5687575723 p := by
  by_cases h : p<4740129
  · exact excludes591492 prime mod lo h
  · exact excludes592516 prime mod (by omega) hi
theorem range4723745to4748321 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4723745≤p) (hi : p<4748321) : Excludes 5687575723 p := by
  by_cases h : p<4731937
  · exact excludes590468 prime mod lo h
  · exact range4731937to4748321 prime mod (by omega) hi
theorem range4699169to4748321 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4699169≤p) (hi : p<4748321) : Excludes 5687575723 p := by
  by_cases h : p<4723745
  · exact range4699169to4723745 prime mod lo h
  · exact range4723745to4748321 prime mod (by omega) hi
theorem range4756513to4772897 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4756513≤p) (hi : p<4772897) : Excludes 5687575723 p := by
  by_cases h : p<4764705
  · exact excludes594564 prime mod lo h
  · exact excludes595588 prime mod (by omega) hi
theorem range4748321to4772897 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4748321≤p) (hi : p<4772897) : Excludes 5687575723 p := by
  by_cases h : p<4756513
  · exact excludes593540 prime mod lo h
  · exact range4756513to4772897 prime mod (by omega) hi
theorem range4772897to4789281 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4772897≤p) (hi : p<4789281) : Excludes 5687575723 p := by
  by_cases h : p<4781089
  · exact excludes596612 prime mod lo h
  · exact excludes597636 prime mod (by omega) hi
theorem range4789281to4805665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4789281≤p) (hi : p<4805665) : Excludes 5687575723 p := by
  by_cases h : p<4797473
  · exact excludes598660 prime mod lo h
  · exact excludes599684 prime mod (by omega) hi
theorem range4772897to4805665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4772897≤p) (hi : p<4805665) : Excludes 5687575723 p := by
  by_cases h : p<4789281
  · exact range4772897to4789281 prime mod lo h
  · exact range4789281to4805665 prime mod (by omega) hi
theorem range4748321to4805665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4748321≤p) (hi : p<4805665) : Excludes 5687575723 p := by
  by_cases h : p<4772897
  · exact range4748321to4772897 prime mod lo h
  · exact range4772897to4805665 prime mod (by omega) hi
theorem range4699169to4805665 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4699169≤p) (hi : p<4805665) : Excludes 5687575723 p := by
  by_cases h : p<4748321
  · exact range4699169to4748321 prime mod lo h
  · exact range4748321to4805665 prime mod (by omega) hi
theorem range4813857to4830241 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4813857≤p) (hi : p<4830241) : Excludes 5687575723 p := by
  by_cases h : p<4822049
  · exact excludes601732 prime mod lo h
  · exact excludes602756 prime mod (by omega) hi
theorem range4805665to4830241 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4805665≤p) (hi : p<4830241) : Excludes 5687575723 p := by
  by_cases h : p<4813857
  · exact excludes600708 prime mod lo h
  · exact range4813857to4830241 prime mod (by omega) hi
theorem range4830241to4846625 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4830241≤p) (hi : p<4846625) : Excludes 5687575723 p := by
  by_cases h : p<4838433
  · exact excludes603780 prime mod lo h
  · exact excludes604804 prime mod (by omega) hi
theorem range4846625to4863009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4846625≤p) (hi : p<4863009) : Excludes 5687575723 p := by
  by_cases h : p<4854817
  · exact excludes605828 prime mod lo h
  · exact excludes606852 prime mod (by omega) hi
theorem range4830241to4863009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4830241≤p) (hi : p<4863009) : Excludes 5687575723 p := by
  by_cases h : p<4846625
  · exact range4830241to4846625 prime mod lo h
  · exact range4846625to4863009 prime mod (by omega) hi
theorem range4805665to4863009 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4805665≤p) (hi : p<4863009) : Excludes 5687575723 p := by
  by_cases h : p<4830241
  · exact range4805665to4830241 prime mod lo h
  · exact range4830241to4863009 prime mod (by omega) hi
theorem range4871201to4887585 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4871201≤p) (hi : p<4887585) : Excludes 5687575723 p := by
  by_cases h : p<4879393
  · exact excludes608900 prime mod lo h
  · exact excludes609924 prime mod (by omega) hi
theorem range4863009to4887585 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4863009≤p) (hi : p<4887585) : Excludes 5687575723 p := by
  by_cases h : p<4871201
  · exact excludes607876 prime mod lo h
  · exact range4871201to4887585 prime mod (by omega) hi
theorem range4887585to4903969 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4887585≤p) (hi : p<4903969) : Excludes 5687575723 p := by
  by_cases h : p<4895777
  · exact excludes610948 prime mod lo h
  · exact excludes611972 prime mod (by omega) hi
theorem range4903969to4920353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4903969≤p) (hi : p<4920353) : Excludes 5687575723 p := by
  by_cases h : p<4912161
  · exact excludes612996 prime mod lo h
  · exact excludes614020 prime mod (by omega) hi
theorem range4887585to4920353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4887585≤p) (hi : p<4920353) : Excludes 5687575723 p := by
  by_cases h : p<4903969
  · exact range4887585to4903969 prime mod lo h
  · exact range4903969to4920353 prime mod (by omega) hi
theorem range4863009to4920353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4863009≤p) (hi : p<4920353) : Excludes 5687575723 p := by
  by_cases h : p<4887585
  · exact range4863009to4887585 prime mod lo h
  · exact range4887585to4920353 prime mod (by omega) hi
theorem range4805665to4920353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4805665≤p) (hi : p<4920353) : Excludes 5687575723 p := by
  by_cases h : p<4863009
  · exact range4805665to4863009 prime mod lo h
  · exact range4863009to4920353 prime mod (by omega) hi
theorem range4699169to4920353 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4699169≤p) (hi : p<4920353) : Excludes 5687575723 p := by
  by_cases h : p<4805665
  · exact range4699169to4805665 prime mod lo h
  · exact range4805665to4920353 prime mod (by omega) hi
theorem range4928545to4944929 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4928545≤p) (hi : p<4944929) : Excludes 5687575723 p := by
  by_cases h : p<4936737
  · exact excludes616068 prime mod lo h
  · exact excludes617092 prime mod (by omega) hi
theorem range4920353to4944929 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4920353≤p) (hi : p<4944929) : Excludes 5687575723 p := by
  by_cases h : p<4928545
  · exact excludes615044 prime mod lo h
  · exact range4928545to4944929 prime mod (by omega) hi
theorem range4953121to4969505 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4953121≤p) (hi : p<4969505) : Excludes 5687575723 p := by
  by_cases h : p<4961313
  · exact excludes619140 prime mod lo h
  · exact excludes620164 prime mod (by omega) hi
theorem range4944929to4969505 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4944929≤p) (hi : p<4969505) : Excludes 5687575723 p := by
  by_cases h : p<4953121
  · exact excludes618116 prime mod lo h
  · exact range4953121to4969505 prime mod (by omega) hi
theorem range4920353to4969505 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4920353≤p) (hi : p<4969505) : Excludes 5687575723 p := by
  by_cases h : p<4944929
  · exact range4920353to4944929 prime mod lo h
  · exact range4944929to4969505 prime mod (by omega) hi
theorem range4977697to4994081 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4977697≤p) (hi : p<4994081) : Excludes 5687575723 p := by
  by_cases h : p<4985889
  · exact excludes622212 prime mod lo h
  · exact excludes623236 prime mod (by omega) hi
theorem range4969505to4994081 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4969505≤p) (hi : p<4994081) : Excludes 5687575723 p := by
  by_cases h : p<4977697
  · exact excludes621188 prime mod lo h
  · exact range4977697to4994081 prime mod (by omega) hi
theorem range4994081to5010465 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4994081≤p) (hi : p<5010465) : Excludes 5687575723 p := by
  by_cases h : p<5002273
  · exact excludes624260 prime mod lo h
  · exact excludes625284 prime mod (by omega) hi
theorem range5010465to5026849 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5010465≤p) (hi : p<5026849) : Excludes 5687575723 p := by
  by_cases h : p<5018657
  · exact excludes626308 prime mod lo h
  · exact excludes627332 prime mod (by omega) hi
theorem range4994081to5026849 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4994081≤p) (hi : p<5026849) : Excludes 5687575723 p := by
  by_cases h : p<5010465
  · exact range4994081to5010465 prime mod lo h
  · exact range5010465to5026849 prime mod (by omega) hi
theorem range4969505to5026849 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4969505≤p) (hi : p<5026849) : Excludes 5687575723 p := by
  by_cases h : p<4994081
  · exact range4969505to4994081 prime mod lo h
  · exact range4994081to5026849 prime mod (by omega) hi
theorem range4920353to5026849 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4920353≤p) (hi : p<5026849) : Excludes 5687575723 p := by
  by_cases h : p<4969505
  · exact range4920353to4969505 prime mod lo h
  · exact range4969505to5026849 prime mod (by omega) hi
theorem range5035041to5051425 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5035041≤p) (hi : p<5051425) : Excludes 5687575723 p := by
  by_cases h : p<5043233
  · exact excludes629380 prime mod lo h
  · exact excludes630404 prime mod (by omega) hi
theorem range5026849to5051425 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5026849≤p) (hi : p<5051425) : Excludes 5687575723 p := by
  by_cases h : p<5035041
  · exact excludes628356 prime mod lo h
  · exact range5035041to5051425 prime mod (by omega) hi
theorem range5051425to5067809 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5051425≤p) (hi : p<5067809) : Excludes 5687575723 p := by
  by_cases h : p<5059617
  · exact excludes631428 prime mod lo h
  · exact excludes632452 prime mod (by omega) hi
theorem range5067809to5084193 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5067809≤p) (hi : p<5084193) : Excludes 5687575723 p := by
  by_cases h : p<5076001
  · exact excludes633476 prime mod lo h
  · exact excludes634500 prime mod (by omega) hi
theorem range5051425to5084193 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5051425≤p) (hi : p<5084193) : Excludes 5687575723 p := by
  by_cases h : p<5067809
  · exact range5051425to5067809 prime mod lo h
  · exact range5067809to5084193 prime mod (by omega) hi
theorem range5026849to5084193 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5026849≤p) (hi : p<5084193) : Excludes 5687575723 p := by
  by_cases h : p<5051425
  · exact range5026849to5051425 prime mod lo h
  · exact range5051425to5084193 prime mod (by omega) hi
theorem range5092385to5108769 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5092385≤p) (hi : p<5108769) : Excludes 5687575723 p := by
  by_cases h : p<5100577
  · exact excludes636548 prime mod lo h
  · exact excludes637572 prime mod (by omega) hi
theorem range5084193to5108769 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5084193≤p) (hi : p<5108769) : Excludes 5687575723 p := by
  by_cases h : p<5092385
  · exact excludes635524 prime mod lo h
  · exact range5092385to5108769 prime mod (by omega) hi
theorem range5108769to5125153 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5108769≤p) (hi : p<5125153) : Excludes 5687575723 p := by
  by_cases h : p<5116961
  · exact excludes638596 prime mod lo h
  · exact excludes639620 prime mod (by omega) hi
theorem range5125153to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5125153≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<5133345
  · exact excludes640644 prime mod lo h
  · exact excludes641668 prime mod (by omega) hi
theorem range5108769to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5108769≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<5125153
  · exact range5108769to5125153 prime mod lo h
  · exact range5125153to5140953 prime mod (by omega) hi
theorem range5084193to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5084193≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<5108769
  · exact range5084193to5108769 prime mod lo h
  · exact range5108769to5140953 prime mod (by omega) hi
theorem range5026849to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 5026849≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<5084193
  · exact range5026849to5084193 prime mod lo h
  · exact range5084193to5140953 prime mod (by omega) hi
theorem range4920353to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4920353≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<5026849
  · exact range4920353to5026849 prime mod lo h
  · exact range5026849to5140953 prime mod (by omega) hi
theorem range4699169to5140953 {p : ℕ} (prime : p.Prime) (mod : p%8=1) (lo : 4699169≤p) (hi : p<5140953) : Excludes 5687575723 p := by
  by_cases h : p<4920353
  · exact range4699169to4920353 prime mod lo h
  · exact range4920353to5140953 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound
