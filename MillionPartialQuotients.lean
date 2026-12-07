import CFWords0
import CFWords16384
import CFWords32768
import CFWords49152
import CFWords65536
import CFWords81920
import CFWords98304
import CFWords114688
import CFWords131072
import CFWords147456
import CFWords163840
import CFWords180224
import CFWords196608
import CFWords212992
import CFWords229376
import CFWords245760
import CFWords262144
import CFWords278528
import CFWords294912
import CFWords311296
import CFWords327680
import CFWords344064
import CFWords360448
import CFWords376832
import CFWords393216
import CFWords409600
import CFWords425984
import CFWords442368
import CFWords458752
import CFWords475136
import CFWords491520
import CFWords507904
import CFWords524288
import CFWords540672
import CFWords557056
import CFWords573440
import CFWords589824
import CFWords606208
import CFWords622592
import CFWords638976
import CFWords655360
import CFWords671744
import CFWords688128
import CFWords704512
import CFWords720896
import CFWords737280
import CFWords753664
import CFWords770048
import CFWords786432
import CFWords802816
import CFWords819200
import CFWords835584
import CFWords851968
import CFWords868352
import CFWords884736
import CFWords901120
import CFWords917504
import CFWords933888
import CFWords950272
import CFWords966656
import CFWords983040
import CFWords999424
import FixedPointBinaryDigits
import RationalCFDigits
namespace MinkowskiCF.Certified
def v16384x49152 : ℕ := v16384x32768*2^32358+v32768x49152
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert16384x49152 : Packet 65015 v16384x49152 32768:=join cert16384x32768 cert32768x49152 (by decide +kernel)
def v0x49152 : ℕ := v0x16384*2^65015+v16384x49152
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x49152 : Packet 97807 v0x49152 49152:=join cert0x16384 cert16384x49152 (by decide +kernel)
def v49152x81920 : ℕ := v49152x65536*2^33073+v65536x81920
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert49152x81920 : Packet 65857 v49152x81920 32768:=join cert49152x65536 cert65536x81920 (by decide +kernel)
def v81920x114688 : ℕ := v81920x98304*2^33072+v98304x114688
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert81920x114688 : Packet 65379 v81920x114688 32768:=join cert81920x98304 cert98304x114688 (by decide +kernel)
def v49152x114688 : ℕ := v49152x81920*2^65379+v81920x114688
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert49152x114688 : Packet 131236 v49152x114688 65536:=join cert49152x81920 cert81920x114688 (by decide +kernel)
def v0x114688 : ℕ := v0x49152*2^131236+v49152x114688
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x114688 : Packet 229043 v0x114688 114688:=join cert0x49152 cert49152x114688 (by decide +kernel)
def v114688x147456 : ℕ := v114688x131072*2^32873+v131072x147456
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert114688x147456 : Packet 65457 v114688x147456 32768:=join cert114688x131072 cert131072x147456 (by decide +kernel)
def v147456x180224 : ℕ := v147456x163840*2^32529+v163840x180224
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert147456x180224 : Packet 65149 v147456x180224 32768:=join cert147456x163840 cert163840x180224 (by decide +kernel)
def v114688x180224 : ℕ := v114688x147456*2^65149+v147456x180224
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert114688x180224 : Packet 130606 v114688x180224 65536:=join cert114688x147456 cert147456x180224 (by decide +kernel)
def v180224x212992 : ℕ := v180224x196608*2^32595+v196608x212992
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert180224x212992 : Packet 65404 v180224x212992 32768:=join cert180224x196608 cert196608x212992 (by decide +kernel)
def v212992x245760 : ℕ := v212992x229376*2^32589+v229376x245760
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert212992x245760 : Packet 65067 v212992x245760 32768:=join cert212992x229376 cert229376x245760 (by decide +kernel)
def v180224x245760 : ℕ := v180224x212992*2^65067+v212992x245760
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert180224x245760 : Packet 130471 v180224x245760 65536:=join cert180224x212992 cert212992x245760 (by decide +kernel)
def v114688x245760 : ℕ := v114688x180224*2^130471+v180224x245760
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert114688x245760 : Packet 261077 v114688x245760 131072:=join cert114688x180224 cert180224x245760 (by decide +kernel)
def v0x245760 : ℕ := v0x114688*2^261077+v114688x245760
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x245760 : Packet 490120 v0x245760 245760:=join cert0x114688 cert114688x245760 (by decide +kernel)
def v245760x278528 : ℕ := v245760x262144*2^32845+v262144x278528
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert245760x278528 : Packet 65566 v245760x278528 32768:=join cert245760x262144 cert262144x278528 (by decide +kernel)
def v278528x311296 : ℕ := v278528x294912*2^32824+v294912x311296
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert278528x311296 : Packet 65785 v278528x311296 32768:=join cert278528x294912 cert294912x311296 (by decide +kernel)
def v245760x311296 : ℕ := v245760x278528*2^65785+v278528x311296
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert245760x311296 : Packet 131351 v245760x311296 65536:=join cert245760x278528 cert278528x311296 (by decide +kernel)
def v311296x344064 : ℕ := v311296x327680*2^32800+v327680x344064
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert311296x344064 : Packet 65688 v311296x344064 32768:=join cert311296x327680 cert327680x344064 (by decide +kernel)
def v344064x376832 : ℕ := v344064x360448*2^32446+v360448x376832
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert344064x376832 : Packet 65203 v344064x376832 32768:=join cert344064x360448 cert360448x376832 (by decide +kernel)
def v311296x376832 : ℕ := v311296x344064*2^65203+v344064x376832
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert311296x376832 : Packet 130891 v311296x376832 65536:=join cert311296x344064 cert344064x376832 (by decide +kernel)
def v245760x376832 : ℕ := v245760x311296*2^130891+v311296x376832
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert245760x376832 : Packet 262242 v245760x376832 131072:=join cert245760x311296 cert311296x376832 (by decide +kernel)
def v376832x409600 : ℕ := v376832x393216*2^32980+v393216x409600
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert376832x409600 : Packet 66024 v376832x409600 32768:=join cert376832x393216 cert393216x409600 (by decide +kernel)
def v409600x442368 : ℕ := v409600x425984*2^32625+v425984x442368
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert409600x442368 : Packet 65581 v409600x442368 32768:=join cert409600x425984 cert425984x442368 (by decide +kernel)
def v376832x442368 : ℕ := v376832x409600*2^65581+v409600x442368
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert376832x442368 : Packet 131605 v376832x442368 65536:=join cert376832x409600 cert409600x442368 (by decide +kernel)
def v442368x475136 : ℕ := v442368x458752*2^32613+v458752x475136
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert442368x475136 : Packet 65259 v442368x475136 32768:=join cert442368x458752 cert458752x475136 (by decide +kernel)
def v475136x507904 : ℕ := v475136x491520*2^32808+v491520x507904
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert475136x507904 : Packet 65461 v475136x507904 32768:=join cert475136x491520 cert491520x507904 (by decide +kernel)
def v442368x507904 : ℕ := v442368x475136*2^65461+v475136x507904
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert442368x507904 : Packet 130720 v442368x507904 65536:=join cert442368x475136 cert475136x507904 (by decide +kernel)
def v376832x507904 : ℕ := v376832x442368*2^130720+v442368x507904
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert376832x507904 : Packet 262325 v376832x507904 131072:=join cert376832x442368 cert442368x507904 (by decide +kernel)
def v245760x507904 : ℕ := v245760x376832*2^262325+v376832x507904
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert245760x507904 : Packet 524567 v245760x507904 262144:=join cert245760x376832 cert376832x507904 (by decide +kernel)
def v0x507904 : ℕ := v0x245760*2^524567+v245760x507904
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x507904 : Packet 1014687 v0x507904 507904:=join cert0x245760 cert245760x507904 (by decide +kernel)
def v524288x557056 : ℕ := v524288x540672*2^32869+v540672x557056
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert524288x557056 : Packet 65584 v524288x557056 32768:=join cert524288x540672 cert540672x557056 (by decide +kernel)
def v507904x557056 : ℕ := v507904x524288*2^65584+v524288x557056
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert507904x557056 : Packet 98399 v507904x557056 49152:=join cert507904x524288 cert524288x557056 (by decide +kernel)
def v557056x589824 : ℕ := v557056x573440*2^32548+v573440x589824
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert557056x589824 : Packet 65619 v557056x589824 32768:=join cert557056x573440 cert573440x589824 (by decide +kernel)
def v589824x622592 : ℕ := v589824x606208*2^32588+v606208x622592
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert589824x622592 : Packet 65643 v589824x622592 32768:=join cert589824x606208 cert606208x622592 (by decide +kernel)
def v557056x622592 : ℕ := v557056x589824*2^65643+v589824x622592
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert557056x622592 : Packet 131262 v557056x622592 65536:=join cert557056x589824 cert589824x622592 (by decide +kernel)
def v507904x622592 : ℕ := v507904x557056*2^131262+v557056x622592
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert507904x622592 : Packet 229661 v507904x622592 114688:=join cert507904x557056 cert557056x622592 (by decide +kernel)
def v622592x655360 : ℕ := v622592x638976*2^32787+v638976x655360
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert622592x655360 : Packet 65523 v622592x655360 32768:=join cert622592x638976 cert638976x655360 (by decide +kernel)
def v655360x688128 : ℕ := v655360x671744*2^32550+v671744x688128
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert655360x688128 : Packet 65270 v655360x688128 32768:=join cert655360x671744 cert671744x688128 (by decide +kernel)
def v622592x688128 : ℕ := v622592x655360*2^65270+v655360x688128
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert622592x688128 : Packet 130793 v622592x688128 65536:=join cert622592x655360 cert655360x688128 (by decide +kernel)
def v688128x720896 : ℕ := v688128x704512*2^32963+v704512x720896
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert688128x720896 : Packet 65680 v688128x720896 32768:=join cert688128x704512 cert704512x720896 (by decide +kernel)
def v720896x753664 : ℕ := v720896x737280*2^32995+v737280x753664
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert720896x753664 : Packet 65899 v720896x753664 32768:=join cert720896x737280 cert737280x753664 (by decide +kernel)
def v688128x753664 : ℕ := v688128x720896*2^65899+v720896x753664
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert688128x753664 : Packet 131579 v688128x753664 65536:=join cert688128x720896 cert720896x753664 (by decide +kernel)
def v622592x753664 : ℕ := v622592x688128*2^131579+v688128x753664
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert622592x753664 : Packet 262372 v622592x753664 131072:=join cert622592x688128 cert688128x753664 (by decide +kernel)
def v507904x753664 : ℕ := v507904x622592*2^262372+v622592x753664
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert507904x753664 : Packet 492033 v507904x753664 245760:=join cert507904x622592 cert622592x753664 (by decide +kernel)
def v753664x786432 : ℕ := v753664x770048*2^32631+v770048x786432
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert753664x786432 : Packet 65037 v753664x786432 32768:=join cert753664x770048 cert770048x786432 (by decide +kernel)
def v786432x819200 : ℕ := v786432x802816*2^32790+v802816x819200
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert786432x819200 : Packet 65679 v786432x819200 32768:=join cert786432x802816 cert802816x819200 (by decide +kernel)
def v753664x819200 : ℕ := v753664x786432*2^65679+v786432x819200
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert753664x819200 : Packet 130716 v753664x819200 65536:=join cert753664x786432 cert786432x819200 (by decide +kernel)
def v819200x851968 : ℕ := v819200x835584*2^32475+v835584x851968
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert819200x851968 : Packet 65337 v819200x851968 32768:=join cert819200x835584 cert835584x851968 (by decide +kernel)
def v851968x884736 : ℕ := v851968x868352*2^32734+v868352x884736
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert851968x884736 : Packet 65677 v851968x884736 32768:=join cert851968x868352 cert868352x884736 (by decide +kernel)
def v819200x884736 : ℕ := v819200x851968*2^65677+v851968x884736
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert819200x884736 : Packet 131014 v819200x884736 65536:=join cert819200x851968 cert851968x884736 (by decide +kernel)
def v753664x884736 : ℕ := v753664x819200*2^131014+v819200x884736
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert753664x884736 : Packet 261730 v753664x884736 131072:=join cert753664x819200 cert819200x884736 (by decide +kernel)
def v884736x917504 : ℕ := v884736x901120*2^32850+v901120x917504
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert884736x917504 : Packet 65485 v884736x917504 32768:=join cert884736x901120 cert901120x917504 (by decide +kernel)
def v917504x950272 : ℕ := v917504x933888*2^32818+v933888x950272
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert917504x950272 : Packet 65828 v917504x950272 32768:=join cert917504x933888 cert933888x950272 (by decide +kernel)
def v884736x950272 : ℕ := v884736x917504*2^65828+v917504x950272
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert884736x950272 : Packet 131313 v884736x950272 65536:=join cert884736x917504 cert917504x950272 (by decide +kernel)
def v950272x983040 : ℕ := v950272x966656*2^32864+v966656x983040
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert950272x983040 : Packet 65765 v950272x983040 32768:=join cert950272x966656 cert966656x983040 (by decide +kernel)
def v983040x1000252 : ℕ := v983040x999424*2^1639+v999424x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert983040x1000252 : Packet 34477 v983040x1000252 17212:=join cert983040x999424 cert999424x1000252 (by decide +kernel)
def v950272x1000252 : ℕ := v950272x983040*2^34477+v983040x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert950272x1000252 : Packet 100242 v950272x1000252 49980:=join cert950272x983040 cert983040x1000252 (by decide +kernel)
def v884736x1000252 : ℕ := v884736x950272*2^100242+v950272x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert884736x1000252 : Packet 231555 v884736x1000252 115516:=join cert884736x950272 cert950272x1000252 (by decide +kernel)
def v753664x1000252 : ℕ := v753664x884736*2^231555+v884736x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert753664x1000252 : Packet 493285 v753664x1000252 246588:=join cert753664x884736 cert884736x1000252 (by decide +kernel)
def v507904x1000252 : ℕ := v507904x753664*2^493285+v753664x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert507904x1000252 : Packet 985318 v507904x1000252 492348:=join cert507904x753664 cert753664x1000252 (by decide +kernel)
def v0x1000252 : ℕ := v0x507904*2^985318+v507904x1000252
set_option maxRecDepth 16000 in
set_option maxHeartbeats 15000000 in
theorem cert0x1000252 : Packet 2000005 v0x1000252 1000252:=join cert0x507904 cert507904x1000252 (by decide +kernel)
open OMA.S_oeis_a048820 Set MinkowskiMidpoints.Batch.Cached MinkowskiLocalSlopes.Mesh.Orbit
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 60000 in
private theorem binary_value : 13*2^2000000+indexTwoMillion=v0x1000252:=by decide +kernel

private theorem inside_ {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {w : ℝ} (hw : w∈Ioo (0:ℝ) (1/2)) (fw : f w=w) : Inside 2000005 v0x1000252 (f w):=by
  have floor:=(lower_half_binary_digits hf hw fw).trans binary_value
  have pos : 0≤(2:ℝ)^2000005*w:=mul_nonneg (by positivity) hw.1.le
  obtain ⟨l,h⟩:=(Nat.floor_eq_iff pos).mp floor
  rw [fw]
  refine ⟨lt_of_le_of_ne l ?_,h⟩
  intro same
  apply no_left_dyadic hf hw fw 2000005 v0x1000252
  apply (eq_div_iff (by positivity : (2:ℝ)^2000005≠0)).mpr
  simpa only [mul_comm w] using same.symm

theorem same_partial_quotients {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) (hy : y∈Ioo (0:ℝ) (1/2)) (fy : f y=y) :
    ∀ i<1000252,coefficient ((G^[i]) x)=coefficient ((G^[i]) y) := by
  exact (cert0x1000252 hf ⟨hx.1,by linarith [hx.2]⟩ ⟨hy.1,by linarith [hy.2]⟩ (inside_ hf hx fx) (inside_ hf hy fy)).1
private theorem index_fits {n j : ℕ} {x : ℝ} (win : Inside n j x) (small : x<1) : j<2^n := by
  have mult:=mul_lt_mul_of_pos_left small (by positivity : (0:ℝ)<2^n)
  rw [mul_one] at mult
  exact_mod_cast win.1.trans mult

theorem exact_partial_quotients {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) (1/2)) (fx : f x=x) :
    ∀ i<1000252,coefficient ((G^[i]) x)=referenceDigits 2000005 v0x1000252 i := by
  have window:=inside_ hf hx fx
  exact packet_values cert0x1000252 hf ⟨hx.1,by linarith [hx.2]⟩ window
    (index_fits window (by rw [fx];linarith [hx.2]))
#print axioms exact_partial_quotients
#print axioms same_partial_quotients
end MinkowskiCF.Certified
