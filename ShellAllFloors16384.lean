import ShellStage12to268
import ShellStage268to524
import ShellStage524to780
import ShellStage780to1036
import ShellStage1036to1292
import ShellStage1292to1548
import ShellStage1548to1804
import ShellStage1804to2060
import ShellStage2060to2316
import ShellStage2316to2572
import ShellStage2572to2828
import ShellStage2828to3084
import ShellStage3084to3340
import ShellStage3340to3596
import ShellStage3596to3852
import ShellStage3852to4108
import ShellStage4108to4364
import ShellStage4364to4620
import ShellStage4620to4876
import ShellStage4876to5132
import ShellStage5132to5388
import ShellStage5388to5644
import ShellStage5644to5900
import ShellStage5900to6156
import ShellStage6156to6412
import ShellStage6412to6668
import ShellStage6668to6924
import ShellStage6924to7180
import ShellStage7180to7436
import ShellStage7436to7692
import ShellStage7692to7948
import ShellStage7948to8204
import ShellStage8204to8460
import ShellStage8460to8716
import ShellStage8716to8972
import ShellStage8972to9228
import ShellStage9228to9484
import ShellStage9484to9740
import ShellStage9740to9996
import ShellStage9996to10252
import ShellStage10252to10508
import ShellStage10508to10764
import ShellStage10764to11020
import ShellStage11020to11276
import ShellStage11276to11532
import ShellStage11532to11788
import ShellStage11788to12044
import ShellStage12044to12300
import ShellStage12300to12556
import ShellStage12556to12812
import ShellStage12812to13068
import ShellStage13068to13324
import ShellStage13324to13580
import ShellStage13580to13836
import ShellStage13836to14092
import ShellStage14092to14348
import ShellStage14348to14604
import ShellStage14604to14860
import ShellStage14860to15116
import ShellStage15116to15372
import ShellStage15372to15628
import ShellStage15628to15884
import ShellStage15884to16140
import ShellStage16140to16385
namespace MinkowskiSeparation.ShellSearch
theorem row12 : layer (2*12)=Stage12.initial:=by decide +kernel
theorem strip12 {e i:ℕ} (l:12 ≤ e) (u:e < 268) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=12) _ l (by omega) idx live
  rw [row12];exact Stage12.safe
theorem row268 : layer (2*268)=Stage268.initial:=by
  have e:=advances 256 12
  rw [row12, Stage12.finish] at e
  exact e.symm
theorem strip268 {e i:ℕ} (l:268 ≤ e) (u:e < 524) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=268) _ l (by omega) idx live
  rw [row268];exact Stage268.safe
theorem row524 : layer (2*524)=Stage524.initial:=by
  have e:=advances 256 268
  rw [row268, Stage268.finish] at e
  exact e.symm
theorem strip524 {e i:ℕ} (l:524 ≤ e) (u:e < 780) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=524) _ l (by omega) idx live
  rw [row524];exact Stage524.safe
theorem row780 : layer (2*780)=Stage780.initial:=by
  have e:=advances 256 524
  rw [row524, Stage524.finish] at e
  exact e.symm
theorem strip780 {e i:ℕ} (l:780 ≤ e) (u:e < 1036) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=780) _ l (by omega) idx live
  rw [row780];exact Stage780.safe
theorem row1036 : layer (2*1036)=Stage1036.initial:=by
  have e:=advances 256 780
  rw [row780, Stage780.finish] at e
  exact e.symm
theorem strip1036 {e i:ℕ} (l:1036 ≤ e) (u:e < 1292) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=1036) _ l (by omega) idx live
  rw [row1036];exact Stage1036.safe
theorem row1292 : layer (2*1292)=Stage1292.initial:=by
  have e:=advances 256 1036
  rw [row1036, Stage1036.finish] at e
  exact e.symm
theorem strip1292 {e i:ℕ} (l:1292 ≤ e) (u:e < 1548) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=1292) _ l (by omega) idx live
  rw [row1292];exact Stage1292.safe
theorem row1548 : layer (2*1548)=Stage1548.initial:=by
  have e:=advances 256 1292
  rw [row1292, Stage1292.finish] at e
  exact e.symm
theorem strip1548 {e i:ℕ} (l:1548 ≤ e) (u:e < 1804) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=1548) _ l (by omega) idx live
  rw [row1548];exact Stage1548.safe
theorem row1804 : layer (2*1804)=Stage1804.initial:=by
  have e:=advances 256 1548
  rw [row1548, Stage1548.finish] at e
  exact e.symm
theorem strip1804 {e i:ℕ} (l:1804 ≤ e) (u:e < 2060) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=1804) _ l (by omega) idx live
  rw [row1804];exact Stage1804.safe
theorem row2060 : layer (2*2060)=Stage2060.initial:=by
  have e:=advances 256 1804
  rw [row1804, Stage1804.finish] at e
  exact e.symm
theorem strip2060 {e i:ℕ} (l:2060 ≤ e) (u:e < 2316) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=2060) _ l (by omega) idx live
  rw [row2060];exact Stage2060.safe
theorem row2316 : layer (2*2316)=Stage2316.initial:=by
  have e:=advances 256 2060
  rw [row2060, Stage2060.finish] at e
  exact e.symm
theorem strip2316 {e i:ℕ} (l:2316 ≤ e) (u:e < 2572) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=2316) _ l (by omega) idx live
  rw [row2316];exact Stage2316.safe
theorem row2572 : layer (2*2572)=Stage2572.initial:=by
  have e:=advances 256 2316
  rw [row2316, Stage2316.finish] at e
  exact e.symm
theorem strip2572 {e i:ℕ} (l:2572 ≤ e) (u:e < 2828) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=2572) _ l (by omega) idx live
  rw [row2572];exact Stage2572.safe
theorem row2828 : layer (2*2828)=Stage2828.initial:=by
  have e:=advances 256 2572
  rw [row2572, Stage2572.finish] at e
  exact e.symm
theorem strip2828 {e i:ℕ} (l:2828 ≤ e) (u:e < 3084) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=2828) _ l (by omega) idx live
  rw [row2828];exact Stage2828.safe
theorem row3084 : layer (2*3084)=Stage3084.initial:=by
  have e:=advances 256 2828
  rw [row2828, Stage2828.finish] at e
  exact e.symm
theorem strip3084 {e i:ℕ} (l:3084 ≤ e) (u:e < 3340) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=3084) _ l (by omega) idx live
  rw [row3084];exact Stage3084.safe
theorem row3340 : layer (2*3340)=Stage3340.initial:=by
  have e:=advances 256 3084
  rw [row3084, Stage3084.finish] at e
  exact e.symm
theorem strip3340 {e i:ℕ} (l:3340 ≤ e) (u:e < 3596) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=3340) _ l (by omega) idx live
  rw [row3340];exact Stage3340.safe
theorem row3596 : layer (2*3596)=Stage3596.initial:=by
  have e:=advances 256 3340
  rw [row3340, Stage3340.finish] at e
  exact e.symm
theorem strip3596 {e i:ℕ} (l:3596 ≤ e) (u:e < 3852) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=3596) _ l (by omega) idx live
  rw [row3596];exact Stage3596.safe
theorem row3852 : layer (2*3852)=Stage3852.initial:=by
  have e:=advances 256 3596
  rw [row3596, Stage3596.finish] at e
  exact e.symm
theorem strip3852 {e i:ℕ} (l:3852 ≤ e) (u:e < 4108) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=3852) _ l (by omega) idx live
  rw [row3852];exact Stage3852.safe
theorem row4108 : layer (2*4108)=Stage4108.initial:=by
  have e:=advances 256 3852
  rw [row3852, Stage3852.finish] at e
  exact e.symm
theorem strip4108 {e i:ℕ} (l:4108 ≤ e) (u:e < 4364) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=4108) _ l (by omega) idx live
  rw [row4108];exact Stage4108.safe
theorem row4364 : layer (2*4364)=Stage4364.initial:=by
  have e:=advances 256 4108
  rw [row4108, Stage4108.finish] at e
  exact e.symm
theorem strip4364 {e i:ℕ} (l:4364 ≤ e) (u:e < 4620) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=4364) _ l (by omega) idx live
  rw [row4364];exact Stage4364.safe
theorem row4620 : layer (2*4620)=Stage4620.initial:=by
  have e:=advances 256 4364
  rw [row4364, Stage4364.finish] at e
  exact e.symm
theorem strip4620 {e i:ℕ} (l:4620 ≤ e) (u:e < 4876) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=4620) _ l (by omega) idx live
  rw [row4620];exact Stage4620.safe
theorem row4876 : layer (2*4876)=Stage4876.initial:=by
  have e:=advances 256 4620
  rw [row4620, Stage4620.finish] at e
  exact e.symm
theorem strip4876 {e i:ℕ} (l:4876 ≤ e) (u:e < 5132) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=4876) _ l (by omega) idx live
  rw [row4876];exact Stage4876.safe
theorem row5132 : layer (2*5132)=Stage5132.initial:=by
  have e:=advances 256 4876
  rw [row4876, Stage4876.finish] at e
  exact e.symm
theorem strip5132 {e i:ℕ} (l:5132 ≤ e) (u:e < 5388) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=5132) _ l (by omega) idx live
  rw [row5132];exact Stage5132.safe
theorem row5388 : layer (2*5388)=Stage5388.initial:=by
  have e:=advances 256 5132
  rw [row5132, Stage5132.finish] at e
  exact e.symm
theorem strip5388 {e i:ℕ} (l:5388 ≤ e) (u:e < 5644) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=5388) _ l (by omega) idx live
  rw [row5388];exact Stage5388.safe
theorem row5644 : layer (2*5644)=Stage5644.initial:=by
  have e:=advances 256 5388
  rw [row5388, Stage5388.finish] at e
  exact e.symm
theorem strip5644 {e i:ℕ} (l:5644 ≤ e) (u:e < 5900) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=5644) _ l (by omega) idx live
  rw [row5644];exact Stage5644.safe
theorem row5900 : layer (2*5900)=Stage5900.initial:=by
  have e:=advances 256 5644
  rw [row5644, Stage5644.finish] at e
  exact e.symm
theorem strip5900 {e i:ℕ} (l:5900 ≤ e) (u:e < 6156) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=5900) _ l (by omega) idx live
  rw [row5900];exact Stage5900.safe
theorem row6156 : layer (2*6156)=Stage6156.initial:=by
  have e:=advances 256 5900
  rw [row5900, Stage5900.finish] at e
  exact e.symm
theorem strip6156 {e i:ℕ} (l:6156 ≤ e) (u:e < 6412) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=6156) _ l (by omega) idx live
  rw [row6156];exact Stage6156.safe
theorem row6412 : layer (2*6412)=Stage6412.initial:=by
  have e:=advances 256 6156
  rw [row6156, Stage6156.finish] at e
  exact e.symm
theorem strip6412 {e i:ℕ} (l:6412 ≤ e) (u:e < 6668) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=6412) _ l (by omega) idx live
  rw [row6412];exact Stage6412.safe
theorem row6668 : layer (2*6668)=Stage6668.initial:=by
  have e:=advances 256 6412
  rw [row6412, Stage6412.finish] at e
  exact e.symm
theorem strip6668 {e i:ℕ} (l:6668 ≤ e) (u:e < 6924) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=6668) _ l (by omega) idx live
  rw [row6668];exact Stage6668.safe
theorem row6924 : layer (2*6924)=Stage6924.initial:=by
  have e:=advances 256 6668
  rw [row6668, Stage6668.finish] at e
  exact e.symm
theorem strip6924 {e i:ℕ} (l:6924 ≤ e) (u:e < 7180) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=6924) _ l (by omega) idx live
  rw [row6924];exact Stage6924.safe
theorem row7180 : layer (2*7180)=Stage7180.initial:=by
  have e:=advances 256 6924
  rw [row6924, Stage6924.finish] at e
  exact e.symm
theorem strip7180 {e i:ℕ} (l:7180 ≤ e) (u:e < 7436) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=7180) _ l (by omega) idx live
  rw [row7180];exact Stage7180.safe
theorem row7436 : layer (2*7436)=Stage7436.initial:=by
  have e:=advances 256 7180
  rw [row7180, Stage7180.finish] at e
  exact e.symm
theorem strip7436 {e i:ℕ} (l:7436 ≤ e) (u:e < 7692) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=7436) _ l (by omega) idx live
  rw [row7436];exact Stage7436.safe
theorem row7692 : layer (2*7692)=Stage7692.initial:=by
  have e:=advances 256 7436
  rw [row7436, Stage7436.finish] at e
  exact e.symm
theorem strip7692 {e i:ℕ} (l:7692 ≤ e) (u:e < 7948) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=7692) _ l (by omega) idx live
  rw [row7692];exact Stage7692.safe
theorem row7948 : layer (2*7948)=Stage7948.initial:=by
  have e:=advances 256 7692
  rw [row7692, Stage7692.finish] at e
  exact e.symm
theorem strip7948 {e i:ℕ} (l:7948 ≤ e) (u:e < 8204) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=7948) _ l (by omega) idx live
  rw [row7948];exact Stage7948.safe
theorem row8204 : layer (2*8204)=Stage8204.initial:=by
  have e:=advances 256 7948
  rw [row7948, Stage7948.finish] at e
  exact e.symm
theorem strip8204 {e i:ℕ} (l:8204 ≤ e) (u:e < 8460) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=8204) _ l (by omega) idx live
  rw [row8204];exact Stage8204.safe
theorem row8460 : layer (2*8460)=Stage8460.initial:=by
  have e:=advances 256 8204
  rw [row8204, Stage8204.finish] at e
  exact e.symm
theorem strip8460 {e i:ℕ} (l:8460 ≤ e) (u:e < 8716) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=8460) _ l (by omega) idx live
  rw [row8460];exact Stage8460.safe
theorem row8716 : layer (2*8716)=Stage8716.initial:=by
  have e:=advances 256 8460
  rw [row8460, Stage8460.finish] at e
  exact e.symm
theorem strip8716 {e i:ℕ} (l:8716 ≤ e) (u:e < 8972) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=8716) _ l (by omega) idx live
  rw [row8716];exact Stage8716.safe
theorem row8972 : layer (2*8972)=Stage8972.initial:=by
  have e:=advances 256 8716
  rw [row8716, Stage8716.finish] at e
  exact e.symm
theorem strip8972 {e i:ℕ} (l:8972 ≤ e) (u:e < 9228) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=8972) _ l (by omega) idx live
  rw [row8972];exact Stage8972.safe
theorem row9228 : layer (2*9228)=Stage9228.initial:=by
  have e:=advances 256 8972
  rw [row8972, Stage8972.finish] at e
  exact e.symm
theorem strip9228 {e i:ℕ} (l:9228 ≤ e) (u:e < 9484) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=9228) _ l (by omega) idx live
  rw [row9228];exact Stage9228.safe
theorem row9484 : layer (2*9484)=Stage9484.initial:=by
  have e:=advances 256 9228
  rw [row9228, Stage9228.finish] at e
  exact e.symm
theorem strip9484 {e i:ℕ} (l:9484 ≤ e) (u:e < 9740) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=9484) _ l (by omega) idx live
  rw [row9484];exact Stage9484.safe
theorem row9740 : layer (2*9740)=Stage9740.initial:=by
  have e:=advances 256 9484
  rw [row9484, Stage9484.finish] at e
  exact e.symm
theorem strip9740 {e i:ℕ} (l:9740 ≤ e) (u:e < 9996) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=9740) _ l (by omega) idx live
  rw [row9740];exact Stage9740.safe
theorem row9996 : layer (2*9996)=Stage9996.initial:=by
  have e:=advances 256 9740
  rw [row9740, Stage9740.finish] at e
  exact e.symm
theorem strip9996 {e i:ℕ} (l:9996 ≤ e) (u:e < 10252) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=9996) _ l (by omega) idx live
  rw [row9996];exact Stage9996.safe
theorem row10252 : layer (2*10252)=Stage10252.initial:=by
  have e:=advances 256 9996
  rw [row9996, Stage9996.finish] at e
  exact e.symm
theorem strip10252 {e i:ℕ} (l:10252 ≤ e) (u:e < 10508) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=10252) _ l (by omega) idx live
  rw [row10252];exact Stage10252.safe
theorem row10508 : layer (2*10508)=Stage10508.initial:=by
  have e:=advances 256 10252
  rw [row10252, Stage10252.finish] at e
  exact e.symm
theorem strip10508 {e i:ℕ} (l:10508 ≤ e) (u:e < 10764) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=10508) _ l (by omega) idx live
  rw [row10508];exact Stage10508.safe
theorem row10764 : layer (2*10764)=Stage10764.initial:=by
  have e:=advances 256 10508
  rw [row10508, Stage10508.finish] at e
  exact e.symm
theorem strip10764 {e i:ℕ} (l:10764 ≤ e) (u:e < 11020) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=10764) _ l (by omega) idx live
  rw [row10764];exact Stage10764.safe
theorem row11020 : layer (2*11020)=Stage11020.initial:=by
  have e:=advances 256 10764
  rw [row10764, Stage10764.finish] at e
  exact e.symm
theorem strip11020 {e i:ℕ} (l:11020 ≤ e) (u:e < 11276) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=11020) _ l (by omega) idx live
  rw [row11020];exact Stage11020.safe
theorem row11276 : layer (2*11276)=Stage11276.initial:=by
  have e:=advances 256 11020
  rw [row11020, Stage11020.finish] at e
  exact e.symm
theorem strip11276 {e i:ℕ} (l:11276 ≤ e) (u:e < 11532) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=11276) _ l (by omega) idx live
  rw [row11276];exact Stage11276.safe
theorem row11532 : layer (2*11532)=Stage11532.initial:=by
  have e:=advances 256 11276
  rw [row11276, Stage11276.finish] at e
  exact e.symm
theorem strip11532 {e i:ℕ} (l:11532 ≤ e) (u:e < 11788) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=11532) _ l (by omega) idx live
  rw [row11532];exact Stage11532.safe
theorem row11788 : layer (2*11788)=Stage11788.initial:=by
  have e:=advances 256 11532
  rw [row11532, Stage11532.finish] at e
  exact e.symm
theorem strip11788 {e i:ℕ} (l:11788 ≤ e) (u:e < 12044) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=11788) _ l (by omega) idx live
  rw [row11788];exact Stage11788.safe
theorem row12044 : layer (2*12044)=Stage12044.initial:=by
  have e:=advances 256 11788
  rw [row11788, Stage11788.finish] at e
  exact e.symm
theorem strip12044 {e i:ℕ} (l:12044 ≤ e) (u:e < 12300) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=12044) _ l (by omega) idx live
  rw [row12044];exact Stage12044.safe
theorem row12300 : layer (2*12300)=Stage12300.initial:=by
  have e:=advances 256 12044
  rw [row12044, Stage12044.finish] at e
  exact e.symm
theorem strip12300 {e i:ℕ} (l:12300 ≤ e) (u:e < 12556) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=12300) _ l (by omega) idx live
  rw [row12300];exact Stage12300.safe
theorem row12556 : layer (2*12556)=Stage12556.initial:=by
  have e:=advances 256 12300
  rw [row12300, Stage12300.finish] at e
  exact e.symm
theorem strip12556 {e i:ℕ} (l:12556 ≤ e) (u:e < 12812) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=12556) _ l (by omega) idx live
  rw [row12556];exact Stage12556.safe
theorem row12812 : layer (2*12812)=Stage12812.initial:=by
  have e:=advances 256 12556
  rw [row12556, Stage12556.finish] at e
  exact e.symm
theorem strip12812 {e i:ℕ} (l:12812 ≤ e) (u:e < 13068) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=12812) _ l (by omega) idx live
  rw [row12812];exact Stage12812.safe
theorem row13068 : layer (2*13068)=Stage13068.initial:=by
  have e:=advances 256 12812
  rw [row12812, Stage12812.finish] at e
  exact e.symm
theorem strip13068 {e i:ℕ} (l:13068 ≤ e) (u:e < 13324) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=13068) _ l (by omega) idx live
  rw [row13068];exact Stage13068.safe
theorem row13324 : layer (2*13324)=Stage13324.initial:=by
  have e:=advances 256 13068
  rw [row13068, Stage13068.finish] at e
  exact e.symm
theorem strip13324 {e i:ℕ} (l:13324 ≤ e) (u:e < 13580) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=13324) _ l (by omega) idx live
  rw [row13324];exact Stage13324.safe
theorem row13580 : layer (2*13580)=Stage13580.initial:=by
  have e:=advances 256 13324
  rw [row13324, Stage13324.finish] at e
  exact e.symm
theorem strip13580 {e i:ℕ} (l:13580 ≤ e) (u:e < 13836) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=13580) _ l (by omega) idx live
  rw [row13580];exact Stage13580.safe
theorem row13836 : layer (2*13836)=Stage13836.initial:=by
  have e:=advances 256 13580
  rw [row13580, Stage13580.finish] at e
  exact e.symm
theorem strip13836 {e i:ℕ} (l:13836 ≤ e) (u:e < 14092) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=13836) _ l (by omega) idx live
  rw [row13836];exact Stage13836.safe
theorem row14092 : layer (2*14092)=Stage14092.initial:=by
  have e:=advances 256 13836
  rw [row13836, Stage13836.finish] at e
  exact e.symm
theorem strip14092 {e i:ℕ} (l:14092 ≤ e) (u:e < 14348) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=14092) _ l (by omega) idx live
  rw [row14092];exact Stage14092.safe
theorem row14348 : layer (2*14348)=Stage14348.initial:=by
  have e:=advances 256 14092
  rw [row14092, Stage14092.finish] at e
  exact e.symm
theorem strip14348 {e i:ℕ} (l:14348 ≤ e) (u:e < 14604) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=14348) _ l (by omega) idx live
  rw [row14348];exact Stage14348.safe
theorem row14604 : layer (2*14604)=Stage14604.initial:=by
  have e:=advances 256 14348
  rw [row14348, Stage14348.finish] at e
  exact e.symm
theorem strip14604 {e i:ℕ} (l:14604 ≤ e) (u:e < 14860) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=14604) _ l (by omega) idx live
  rw [row14604];exact Stage14604.safe
theorem row14860 : layer (2*14860)=Stage14860.initial:=by
  have e:=advances 256 14604
  rw [row14604, Stage14604.finish] at e
  exact e.symm
theorem strip14860 {e i:ℕ} (l:14860 ≤ e) (u:e < 15116) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=14860) _ l (by omega) idx live
  rw [row14860];exact Stage14860.safe
theorem row15116 : layer (2*15116)=Stage15116.initial:=by
  have e:=advances 256 14860
  rw [row14860, Stage14860.finish] at e
  exact e.symm
theorem strip15116 {e i:ℕ} (l:15116 ≤ e) (u:e < 15372) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=15116) _ l (by omega) idx live
  rw [row15116];exact Stage15116.safe
theorem row15372 : layer (2*15372)=Stage15372.initial:=by
  have e:=advances 256 15116
  rw [row15116, Stage15116.finish] at e
  exact e.symm
theorem strip15372 {e i:ℕ} (l:15372 ≤ e) (u:e < 15628) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=15372) _ l (by omega) idx live
  rw [row15372];exact Stage15372.safe
theorem row15628 : layer (2*15628)=Stage15628.initial:=by
  have e:=advances 256 15372
  rw [row15372, Stage15372.finish] at e
  exact e.symm
theorem strip15628 {e i:ℕ} (l:15628 ≤ e) (u:e < 15884) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=15628) _ l (by omega) idx live
  rw [row15628];exact Stage15628.safe
theorem row15884 : layer (2*15884)=Stage15884.initial:=by
  have e:=advances 256 15628
  rw [row15628, Stage15628.finish] at e
  exact e.symm
theorem strip15884 {e i:ℕ} (l:15884 ≤ e) (u:e < 16140) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=256) (e:=15884) _ l (by omega) idx live
  rw [row15884];exact Stage15884.safe
theorem row16140 : layer (2*16140)=Stage16140.initial:=by
  have e:=advances 256 15884
  rw [row15884, Stage15884.finish] at e
  exact e.symm
theorem strip16140 {e i:ℕ} (l:16140 ≤ e) (u:e < 16385) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  apply between_sound (t:=245) (e:=16140) _ l (by omega) idx live
  rw [row16140];exact Stage16140.safe
theorem allFloors16384 {e i:ℕ} (lo:12 ≤ e) (hi:e < 16385) (idx:i < 2^(2*e)) (live:Expanded (mesh (2*e) i)) : 2^(e+1) ≤ min (mesh (2*e) i).b (mesh (2*e) i).d:=by
  by_cases end268:e < 268
  · exact strip12 (by omega) end268 idx live
  by_cases end524:e < 524
  · exact strip268 (by omega) end524 idx live
  by_cases end780:e < 780
  · exact strip524 (by omega) end780 idx live
  by_cases end1036:e < 1036
  · exact strip780 (by omega) end1036 idx live
  by_cases end1292:e < 1292
  · exact strip1036 (by omega) end1292 idx live
  by_cases end1548:e < 1548
  · exact strip1292 (by omega) end1548 idx live
  by_cases end1804:e < 1804
  · exact strip1548 (by omega) end1804 idx live
  by_cases end2060:e < 2060
  · exact strip1804 (by omega) end2060 idx live
  by_cases end2316:e < 2316
  · exact strip2060 (by omega) end2316 idx live
  by_cases end2572:e < 2572
  · exact strip2316 (by omega) end2572 idx live
  by_cases end2828:e < 2828
  · exact strip2572 (by omega) end2828 idx live
  by_cases end3084:e < 3084
  · exact strip2828 (by omega) end3084 idx live
  by_cases end3340:e < 3340
  · exact strip3084 (by omega) end3340 idx live
  by_cases end3596:e < 3596
  · exact strip3340 (by omega) end3596 idx live
  by_cases end3852:e < 3852
  · exact strip3596 (by omega) end3852 idx live
  by_cases end4108:e < 4108
  · exact strip3852 (by omega) end4108 idx live
  by_cases end4364:e < 4364
  · exact strip4108 (by omega) end4364 idx live
  by_cases end4620:e < 4620
  · exact strip4364 (by omega) end4620 idx live
  by_cases end4876:e < 4876
  · exact strip4620 (by omega) end4876 idx live
  by_cases end5132:e < 5132
  · exact strip4876 (by omega) end5132 idx live
  by_cases end5388:e < 5388
  · exact strip5132 (by omega) end5388 idx live
  by_cases end5644:e < 5644
  · exact strip5388 (by omega) end5644 idx live
  by_cases end5900:e < 5900
  · exact strip5644 (by omega) end5900 idx live
  by_cases end6156:e < 6156
  · exact strip5900 (by omega) end6156 idx live
  by_cases end6412:e < 6412
  · exact strip6156 (by omega) end6412 idx live
  by_cases end6668:e < 6668
  · exact strip6412 (by omega) end6668 idx live
  by_cases end6924:e < 6924
  · exact strip6668 (by omega) end6924 idx live
  by_cases end7180:e < 7180
  · exact strip6924 (by omega) end7180 idx live
  by_cases end7436:e < 7436
  · exact strip7180 (by omega) end7436 idx live
  by_cases end7692:e < 7692
  · exact strip7436 (by omega) end7692 idx live
  by_cases end7948:e < 7948
  · exact strip7692 (by omega) end7948 idx live
  by_cases end8204:e < 8204
  · exact strip7948 (by omega) end8204 idx live
  by_cases end8460:e < 8460
  · exact strip8204 (by omega) end8460 idx live
  by_cases end8716:e < 8716
  · exact strip8460 (by omega) end8716 idx live
  by_cases end8972:e < 8972
  · exact strip8716 (by omega) end8972 idx live
  by_cases end9228:e < 9228
  · exact strip8972 (by omega) end9228 idx live
  by_cases end9484:e < 9484
  · exact strip9228 (by omega) end9484 idx live
  by_cases end9740:e < 9740
  · exact strip9484 (by omega) end9740 idx live
  by_cases end9996:e < 9996
  · exact strip9740 (by omega) end9996 idx live
  by_cases end10252:e < 10252
  · exact strip9996 (by omega) end10252 idx live
  by_cases end10508:e < 10508
  · exact strip10252 (by omega) end10508 idx live
  by_cases end10764:e < 10764
  · exact strip10508 (by omega) end10764 idx live
  by_cases end11020:e < 11020
  · exact strip10764 (by omega) end11020 idx live
  by_cases end11276:e < 11276
  · exact strip11020 (by omega) end11276 idx live
  by_cases end11532:e < 11532
  · exact strip11276 (by omega) end11532 idx live
  by_cases end11788:e < 11788
  · exact strip11532 (by omega) end11788 idx live
  by_cases end12044:e < 12044
  · exact strip11788 (by omega) end12044 idx live
  by_cases end12300:e < 12300
  · exact strip12044 (by omega) end12300 idx live
  by_cases end12556:e < 12556
  · exact strip12300 (by omega) end12556 idx live
  by_cases end12812:e < 12812
  · exact strip12556 (by omega) end12812 idx live
  by_cases end13068:e < 13068
  · exact strip12812 (by omega) end13068 idx live
  by_cases end13324:e < 13324
  · exact strip13068 (by omega) end13324 idx live
  by_cases end13580:e < 13580
  · exact strip13324 (by omega) end13580 idx live
  by_cases end13836:e < 13836
  · exact strip13580 (by omega) end13836 idx live
  by_cases end14092:e < 14092
  · exact strip13836 (by omega) end14092 idx live
  by_cases end14348:e < 14348
  · exact strip14092 (by omega) end14348 idx live
  by_cases end14604:e < 14604
  · exact strip14348 (by omega) end14604 idx live
  by_cases end14860:e < 14860
  · exact strip14604 (by omega) end14860 idx live
  by_cases end15116:e < 15116
  · exact strip14860 (by omega) end15116 idx live
  by_cases end15372:e < 15372
  · exact strip15116 (by omega) end15372 idx live
  by_cases end15628:e < 15628
  · exact strip15372 (by omega) end15628 idx live
  by_cases end15884:e < 15884
  · exact strip15628 (by omega) end15884 idx live
  by_cases end16140:e < 16140
  · exact strip15884 (by omega) end16140 idx live
  exact strip16140 (by omega) hi idx live
#print axioms allFloors16384
end MinkowskiSeparation.ShellSearch
