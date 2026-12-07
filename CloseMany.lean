import CompactPure
import CompactRow26
import CompactRow27
import CompactRow28
import CompactRow29
import CompactRow30
import CompactRow31
import CompactRow32
import CompactRow33
import CompactRow34
import CompactRow35
import CompactRow36
import CompactRow37
import CompactRow38
import CompactRow39
import CompactRow40
import CompactRow41
import CompactRow42
import CompactRow43
import CompactRow44
import CompactRow45
import CompactRow46
import CompactRow47
import CompactRow48
import CompactRow49
import CompactRow50
import CompactRow51
import CompactRow9
import MixedBlock0
import MixedBlock1
import MixedBlock10
import MixedBlock11
import MixedBlock12
import MixedBlock13
import MixedBlock2
import MixedBlock3
import MixedBlock4
import MixedBlock5
import MixedBlock6
import MixedBlock7
import MixedBlock8
import MixedBlock9
import MixedInput
import MixedRows
import WholeReduction
namespace FourthKernel.Many1
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem add_group (f : ℕ → ℕ)
    (h0 : f 0=835468)
    (h1 : f 1=1016130)
    (h2 : f 2=1239377)
    (h3 : f 3=1510517)
    (h4 : f 4=1826686)
    (h5 : f 5=2130445)
    (h6 : f 6=2162133)
    (h7 : f 7=1463599)
    (h8 : f 8=620541)
    (h9 : f 9=380525)
    (h10 : f 10=336307)
    (h11 : f 11=344751)
    (h12 : f 12=384056)
    (h13 : f 13=449770)
    (h14 : f 14=541849)
    (h15 : f 15=661688)
    (h16 : f 16=811193)
    (h17 : f 17=995479)
    (h18 : f 18=1220921)
    (h19 : f 19=1492927)
    (h20 : f 20=1809510)
    (h21 : f 21=2117734)
    (h22 : f 22=2176898)
    (h23 : f 23=1554392)
    (h24 : f 24=741397)
    (h25 : f 25=495106)
    (h26 : f 26=467602)
    (h27 : f 27=505361)
    (h28 : f 28=581864)
    (h29 : f 29=691954)
    (h30 : f 30=835466)
    (h31 : f 31=1016154)
    (h32 : f 32=1239746)
    (h33 : f 33=1513969)
    (h34 : f 34=1851044)
    (h35 : f 35=2268893)
    (h36 : f 36=2787641)
    (h37 : f 37=3414468)
    (h38 : f 38=4161824)
    (h39 : f 39=5053681)
    (h40 : f 40=6102217)
    (h41 : f 41=7324707)
    (h91 : f 91=467602)
    (h92 : f 92=505361)
    (h93 : f 93=581864)
    (h94 : f 94=691954)
    (h95 : f 95=835466)
    (h96 : f 96=1016154)
    (h97 : f 97=1239745)
    (h98 : f 98=1513941)
    (h99 : f 99=1850612)
    (h100 : f 100=2264494)
    (h101 : f 101=2753510)
    (h102 : f 102=3202112)
    (h103 : f 103=3139320)
    (h104 : f 104=1888050)
    (h105 : f 105=748064)
    (h106 : f 106=495109)
    (h107 : f 107=467602)
    (h108 : f 108=505361)
    (h109 : f 109=581864)
    (h110 : f 110=691954)
    (h111 : f 111=835466)
    (h112 : f 112=1016154)
    (h113 : f 113=1239746)
    (h114 : f 114=1513969)
    (h115 : f 115=1851044)
    (h116 : f 116=2268893)
    (h117 : f 117=2787641)
    (h118 : f 118=3414468)
    (h119 : f 119=4161824)
    (h120 : f 120=5053681)
    (h121 : f 121=6102217)
    (h122 : f 122=7324707)
    (h155 : f 155=467604)
    (h156 : f 156=505363)
    (h157 : f 157=581866)
    (h158 : f 158=691956)
    (h159 : f 159=835468)
    (h160 : f 160=1016156)
    (h161 : f 161=1239747)
    (h162 : f 162=1513943)
    (h163 : f 163=1850614)
    (h164 : f 164=2264496)
    (h165 : f 165=2753512)
    (h166 : f 166=3202114)
    (h167 : f 167=3139322)
    (h168 : f 168=1888052)
    (h169 : f 169=748066)
    (h170 : f 170=495111)
    (h171 : f 171=467604)
    (h172 : f 172=505363)
    (h173 : f 173=581866)
    (h174 : f 174=691956)
    (h175 : f 175=835468)
    (h176 : f 176=1016156)
    (h177 : f 177=1239748)
    (h178 : f 178=1513971)
    (h179 : f 179=1851046)
    (h180 : f 180=2268895)
    (h181 : f 181=2787643)
    (h182 : f 182=3414470)
    (h183 : f 183=4161826)
    (h184 : f 184=5053683)
    (h185 : f 185=6102219)
    (h186 : f 186=7324709)
    (h236 : f 236=467604)
    (h237 : f 237=505363)
    (h238 : f 238=581866)
    (h239 : f 239=691956)
    : (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,236,237,238,239] : List ℕ).map f).sum=197402741 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h91,h92,h93,h94,h95,h96,h97,h98,h99,h100,h101,h102,h103,h104,h105,h106,h107,h108,h109,h110,h111,h112,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122,h155,h156,h157,h158,h159,h160,h161,h162,h163,h164,h165,h166,h167,h168,h169,h170,h171,h172,h173,h174,h175,h176,h177,h178,h179,h180,h181,h182,h183,h184,h185,h186,h236,h237,h238,h239,Nat.reduceAdd]

set_option maxRecDepth 16000 in
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H1 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,236,237,238,239] : List ℕ).map f).sum=197402741
  exact add_group f
    ((eq 0).trans PrimeFourthUniversal.Mixed.Block0.count0)
    ((eq 1).trans PrimeFourthUniversal.Mixed.Block0.count1)
    ((eq 2).trans PrimeFourthUniversal.Mixed.Block0.count2)
    ((eq 3).trans PrimeFourthUniversal.Mixed.Block0.count3)
    ((eq 4).trans PrimeFourthUniversal.Mixed.Block0.count4)
    ((eq 5).trans PrimeFourthUniversal.Mixed.Block0.count5)
    ((eq 6).trans PrimeFourthUniversal.Mixed.Block0.count6)
    ((eq 7).trans PrimeFourthUniversal.Mixed.Block0.count7)
    ((eq 8).trans PrimeFourthUniversal.Mixed.Block1.count8)
    ((eq 9).trans PrimeFourthUniversal.Mixed.Block1.count9)
    ((eq 10).trans PrimeFourthUniversal.Mixed.Block1.count10)
    ((eq 11).trans PrimeFourthUniversal.Mixed.Block1.count11)
    ((eq 12).trans PrimeFourthUniversal.Mixed.Block1.count12)
    ((eq 13).trans PrimeFourthUniversal.Mixed.Block1.count13)
    ((eq 14).trans PrimeFourthUniversal.Mixed.Block1.count14)
    ((eq 15).trans PrimeFourthUniversal.Mixed.Block1.count15)
    ((eq 16).trans PrimeFourthUniversal.Mixed.Block2.count16)
    ((eq 17).trans PrimeFourthUniversal.Mixed.Block2.count17)
    ((eq 18).trans PrimeFourthUniversal.Mixed.Block2.count18)
    ((eq 19).trans PrimeFourthUniversal.Mixed.Block2.count19)
    ((eq 20).trans PrimeFourthUniversal.Mixed.Block2.count20)
    ((eq 21).trans PrimeFourthUniversal.Mixed.Block2.count21)
    ((eq 22).trans PrimeFourthUniversal.Mixed.Block2.count22)
    ((eq 23).trans PrimeFourthUniversal.Mixed.Block2.count23)
    ((eq 24).trans PrimeFourthUniversal.Mixed.Block3.count24)
    ((eq 25).trans PrimeFourthUniversal.Mixed.Block3.count25)
    ((eq 26).trans PrimeFourthUniversal.Mixed.Block3.count26)
    ((eq 27).trans PrimeFourthUniversal.Mixed.Block3.count27)
    ((eq 28).trans PrimeFourthUniversal.Mixed.Block3.count28)
    ((eq 29).trans PrimeFourthUniversal.Mixed.Block3.count29)
    ((eq 30).trans PrimeFourthUniversal.Mixed.Block3.count30)
    ((eq 31).trans PrimeFourthUniversal.Mixed.Block3.count31)
    ((eq 32).trans PrimeFourthUniversal.Mixed.Block4.count32)
    ((eq 33).trans PrimeFourthUniversal.Mixed.Block4.count33)
    ((eq 34).trans PrimeFourthUniversal.Mixed.Block4.count34)
    ((eq 35).trans PrimeFourthUniversal.Mixed.Block4.count35)
    ((eq 36).trans PrimeFourthUniversal.Mixed.Block4.count36)
    ((eq 37).trans PrimeFourthUniversal.Mixed.Block4.count37)
    ((eq 38).trans PrimeFourthUniversal.Mixed.Block4.count38)
    ((eq 39).trans PrimeFourthUniversal.Mixed.Block4.count39)
    ((eq 40).trans PrimeFourthUniversal.Mixed.Block5.count40)
    ((eq 41).trans PrimeFourthUniversal.Mixed.Block5.count41)
    ((eq 91).trans PrimeFourthUniversal.Mixed.Block5.count91)
    ((eq 92).trans PrimeFourthUniversal.Mixed.Block5.count92)
    ((eq 93).trans PrimeFourthUniversal.Mixed.Block5.count93)
    ((eq 94).trans PrimeFourthUniversal.Mixed.Block5.count94)
    ((eq 95).trans PrimeFourthUniversal.Mixed.Block5.count95)
    ((eq 96).trans PrimeFourthUniversal.Mixed.Block5.count96)
    ((eq 97).trans PrimeFourthUniversal.Mixed.Block6.count97)
    ((eq 98).trans PrimeFourthUniversal.Mixed.Block6.count98)
    ((eq 99).trans PrimeFourthUniversal.Mixed.Block6.count99)
    ((eq 100).trans PrimeFourthUniversal.Mixed.Block6.count100)
    ((eq 101).trans PrimeFourthUniversal.Mixed.Block6.count101)
    ((eq 102).trans PrimeFourthUniversal.Mixed.Block6.count102)
    ((eq 103).trans PrimeFourthUniversal.Mixed.Block6.count103)
    ((eq 104).trans PrimeFourthUniversal.Mixed.Block6.count104)
    ((eq 105).trans PrimeFourthUniversal.Mixed.Block7.count105)
    ((eq 106).trans PrimeFourthUniversal.Mixed.Block7.count106)
    ((eq 107).trans PrimeFourthUniversal.Mixed.Block7.count107)
    ((eq 108).trans PrimeFourthUniversal.Mixed.Block7.count108)
    ((eq 109).trans PrimeFourthUniversal.Mixed.Block7.count109)
    ((eq 110).trans PrimeFourthUniversal.Mixed.Block7.count110)
    ((eq 111).trans PrimeFourthUniversal.Mixed.Block7.count111)
    ((eq 112).trans PrimeFourthUniversal.Mixed.Block7.count112)
    ((eq 113).trans PrimeFourthUniversal.Mixed.Block8.count113)
    ((eq 114).trans PrimeFourthUniversal.Mixed.Block8.count114)
    ((eq 115).trans PrimeFourthUniversal.Mixed.Block8.count115)
    ((eq 116).trans PrimeFourthUniversal.Mixed.Block8.count116)
    ((eq 117).trans PrimeFourthUniversal.Mixed.Block8.count117)
    ((eq 118).trans PrimeFourthUniversal.Mixed.Block8.count118)
    ((eq 119).trans PrimeFourthUniversal.Mixed.Block8.count119)
    ((eq 120).trans PrimeFourthUniversal.Mixed.Block8.count120)
    ((eq 121).trans PrimeFourthUniversal.Mixed.Block9.count121)
    ((eq 122).trans PrimeFourthUniversal.Mixed.Block9.count122)
    ((eq 155).trans PrimeFourthUniversal.Mixed.Block9.count155)
    ((eq 156).trans PrimeFourthUniversal.Mixed.Block9.count156)
    ((eq 157).trans PrimeFourthUniversal.Mixed.Block9.count157)
    ((eq 158).trans PrimeFourthUniversal.Mixed.Block9.count158)
    ((eq 159).trans PrimeFourthUniversal.Mixed.Block9.count159)
    ((eq 160).trans PrimeFourthUniversal.Mixed.Block9.count160)
    ((eq 161).trans PrimeFourthUniversal.Mixed.Block10.count161)
    ((eq 162).trans PrimeFourthUniversal.Mixed.Block10.count162)
    ((eq 163).trans PrimeFourthUniversal.Mixed.Block10.count163)
    ((eq 164).trans PrimeFourthUniversal.Mixed.Block10.count164)
    ((eq 165).trans PrimeFourthUniversal.Mixed.Block10.count165)
    ((eq 166).trans PrimeFourthUniversal.Mixed.Block10.count166)
    ((eq 167).trans PrimeFourthUniversal.Mixed.Block10.count167)
    ((eq 168).trans PrimeFourthUniversal.Mixed.Block10.count168)
    ((eq 169).trans PrimeFourthUniversal.Mixed.Block11.count169)
    ((eq 170).trans PrimeFourthUniversal.Mixed.Block11.count170)
    ((eq 171).trans PrimeFourthUniversal.Mixed.Block11.count171)
    ((eq 172).trans PrimeFourthUniversal.Mixed.Block11.count172)
    ((eq 173).trans PrimeFourthUniversal.Mixed.Block11.count173)
    ((eq 174).trans PrimeFourthUniversal.Mixed.Block11.count174)
    ((eq 175).trans PrimeFourthUniversal.Mixed.Block11.count175)
    ((eq 176).trans PrimeFourthUniversal.Mixed.Block11.count176)
    ((eq 177).trans PrimeFourthUniversal.Mixed.Block12.count177)
    ((eq 178).trans PrimeFourthUniversal.Mixed.Block12.count178)
    ((eq 179).trans PrimeFourthUniversal.Mixed.Block12.count179)
    ((eq 180).trans PrimeFourthUniversal.Mixed.Block12.count180)
    ((eq 181).trans PrimeFourthUniversal.Mixed.Block12.count181)
    ((eq 182).trans PrimeFourthUniversal.Mixed.Block12.count182)
    ((eq 183).trans PrimeFourthUniversal.Mixed.Block12.count183)
    ((eq 184).trans PrimeFourthUniversal.Mixed.Block12.count184)
    ((eq 185).trans PrimeFourthUniversal.Mixed.Block13.count185)
    ((eq 186).trans PrimeFourthUniversal.Mixed.Block13.count186)
    ((eq 236).trans PrimeFourthUniversal.Mixed.Block13.count236)
    ((eq 237).trans PrimeFourthUniversal.Mixed.Block13.count237)
    ((eq 238).trans PrimeFourthUniversal.Mixed.Block13.count238)
    ((eq 239).trans PrimeFourthUniversal.Mixed.Block13.count239)
end FourthKernel.Many1
namespace FourthKernel.Many2
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem add_group (f : ℕ → ℕ)
    (h42 : f 42=8746253)
    (h43 : f 43=10390163)
    (h44 : f 44=12277806)
    (h45 : f 45=14437416)
    (h46 : f 46=16895331)
    (h47 : f 47=19679009)
    (h48 : f 48=22826758)
    (h49 : f 49=26378703)
    (h50 : f 50=30392235)
    (h90 : f 90=495109)
    (h123 : f 123=8746253)
    (h124 : f 124=10390163)
    (h125 : f 125=12277806)
    (h126 : f 126=14437416)
    (h127 : f 127=16895331)
    (h128 : f 128=19679009)
    (h129 : f 129=22826758)
    (h130 : f 130=26378703)
    (h131 : f 131=30392235)
    (h154 : f 154=495111)
    (h187 : f 187=8746255)
    (h188 : f 188=10390165)
    (h189 : f 189=12277808)
    (h190 : f 190=14437418)
    (h191 : f 191=16895333)
    (h192 : f 192=19679011)
    (h193 : f 193=22826760)
    (h194 : f 194=26378705)
    (h195 : f 195=30392237)
    (h235 : f 235=495111)
    : (([42,43,44,45,46,47,48,49,50,90,123,124,125,126,127,128,129,130,131,154,187,188,189,190,191,192,193,194,195,235] : List ℕ).map f).sum=487556371 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h42,h43,h44,h45,h46,h47,h48,h49,h50,h90,h123,h124,h125,h126,h127,h128,h129,h130,h131,h154,h187,h188,h189,h190,h191,h192,h193,h194,h195,h235,Nat.reduceAdd]

set_option maxRecDepth 16000 in
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H2 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (([42,43,44,45,46,47,48,49,50,90,123,124,125,126,127,128,129,130,131,154,187,188,189,190,191,192,193,194,195,235] : List ℕ).map f).sum=487556371
  exact add_group f
    ((eq 42).trans PrimeFourthUniversal.Compact.Row26.count42)
    ((eq 43).trans PrimeFourthUniversal.Compact.Row27.count43)
    ((eq 44).trans PrimeFourthUniversal.Compact.Row28.count44)
    ((eq 45).trans PrimeFourthUniversal.Compact.Row29.count45)
    ((eq 46).trans PrimeFourthUniversal.Compact.Row30.count46)
    ((eq 47).trans PrimeFourthUniversal.Compact.Row31.count47)
    ((eq 48).trans PrimeFourthUniversal.Compact.Row32.count48)
    ((eq 49).trans PrimeFourthUniversal.Compact.Row33.count49)
    ((eq 50).trans PrimeFourthUniversal.Compact.Row34.count50)
    ((eq 90).trans PrimeFourthUniversal.Compact.Row9.count90)
    ((eq 123).trans PrimeFourthUniversal.Compact.Row26.count123)
    ((eq 124).trans PrimeFourthUniversal.Compact.Row27.count124)
    ((eq 125).trans PrimeFourthUniversal.Compact.Row28.count125)
    ((eq 126).trans PrimeFourthUniversal.Compact.Row29.count126)
    ((eq 127).trans PrimeFourthUniversal.Compact.Row30.count127)
    ((eq 128).trans PrimeFourthUniversal.Compact.Row31.count128)
    ((eq 129).trans PrimeFourthUniversal.Compact.Row32.count129)
    ((eq 130).trans PrimeFourthUniversal.Compact.Row33.count130)
    ((eq 131).trans PrimeFourthUniversal.Compact.Row34.count131)
    ((eq 154).trans PrimeFourthUniversal.Compact.Row9.count154)
    ((eq 187).trans PrimeFourthUniversal.Compact.Row26.count187)
    ((eq 188).trans PrimeFourthUniversal.Compact.Row27.count188)
    ((eq 189).trans PrimeFourthUniversal.Compact.Row28.count189)
    ((eq 190).trans PrimeFourthUniversal.Compact.Row29.count190)
    ((eq 191).trans PrimeFourthUniversal.Compact.Row30.count191)
    ((eq 192).trans PrimeFourthUniversal.Compact.Row31.count192)
    ((eq 193).trans PrimeFourthUniversal.Compact.Row32.count193)
    ((eq 194).trans PrimeFourthUniversal.Compact.Row33.count194)
    ((eq 195).trans PrimeFourthUniversal.Compact.Row34.count195)
    ((eq 235).trans PrimeFourthUniversal.Compact.Row9.count235)
end FourthKernel.Many2
namespace FourthKernel.Many3
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem add_group (f : ℕ → ℕ)
    (h51 : f 51=34927596)
    (h52 : f 52=40055247)
    (h53 : f 53=45830509)
    (h54 : f 54=52292162)
    (h55 : f 55=59489942)
    (h56 : f 56=67474056)
    (h57 : f 57=76306417)
    (h58 : f 58=86048865)
    (h59 : f 59=96767356)
    (h132 : f 132=34927596)
    (h133 : f 133=40055247)
    (h134 : f 134=45830509)
    (h135 : f 135=52292162)
    (h136 : f 136=59489942)
    (h137 : f 137=67474056)
    (h138 : f 138=76306417)
    (h139 : f 139=86048865)
    (h140 : f 140=96767356)
    (h196 : f 196=34927598)
    (h197 : f 197=40055249)
    (h198 : f 198=45830511)
    (h199 : f 199=52292164)
    (h200 : f 200=59489944)
    (h201 : f 201=67474058)
    (h202 : f 202=76306419)
    (h203 : f 203=86048867)
    (h204 : f 204=96767358)
    : (([51,52,53,54,55,56,57,58,59,132,133,134,135,136,137,138,139,140,196,197,198,199,200,201,202,203,204] : List ℕ).map f).sum=1677576468 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h51,h52,h53,h54,h55,h56,h57,h58,h59,h132,h133,h134,h135,h136,h137,h138,h139,h140,h196,h197,h198,h199,h200,h201,h202,h203,h204,Nat.reduceAdd]

set_option maxRecDepth 16000 in
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H3 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (([51,52,53,54,55,56,57,58,59,132,133,134,135,136,137,138,139,140,196,197,198,199,200,201,202,203,204] : List ℕ).map f).sum=1677576468
  exact add_group f
    ((eq 51).trans PrimeFourthUniversal.Compact.Row35.count51)
    ((eq 52).trans PrimeFourthUniversal.Compact.Row36.count52)
    ((eq 53).trans PrimeFourthUniversal.Compact.Row37.count53)
    ((eq 54).trans PrimeFourthUniversal.Compact.Row38.count54)
    ((eq 55).trans PrimeFourthUniversal.Compact.Row39.count55)
    ((eq 56).trans PrimeFourthUniversal.Compact.Row40.count56)
    ((eq 57).trans PrimeFourthUniversal.Compact.Row41.count57)
    ((eq 58).trans PrimeFourthUniversal.Compact.Row42.count58)
    ((eq 59).trans PrimeFourthUniversal.Compact.Row43.count59)
    ((eq 132).trans PrimeFourthUniversal.Compact.Row35.count132)
    ((eq 133).trans PrimeFourthUniversal.Compact.Row36.count133)
    ((eq 134).trans PrimeFourthUniversal.Compact.Row37.count134)
    ((eq 135).trans PrimeFourthUniversal.Compact.Row38.count135)
    ((eq 136).trans PrimeFourthUniversal.Compact.Row39.count136)
    ((eq 137).trans PrimeFourthUniversal.Compact.Row40.count137)
    ((eq 138).trans PrimeFourthUniversal.Compact.Row41.count138)
    ((eq 139).trans PrimeFourthUniversal.Compact.Row42.count139)
    ((eq 140).trans PrimeFourthUniversal.Compact.Row43.count140)
    ((eq 196).trans PrimeFourthUniversal.Compact.Row35.count196)
    ((eq 197).trans PrimeFourthUniversal.Compact.Row36.count197)
    ((eq 198).trans PrimeFourthUniversal.Compact.Row37.count198)
    ((eq 199).trans PrimeFourthUniversal.Compact.Row38.count199)
    ((eq 200).trans PrimeFourthUniversal.Compact.Row39.count200)
    ((eq 201).trans PrimeFourthUniversal.Compact.Row40.count201)
    ((eq 202).trans PrimeFourthUniversal.Compact.Row41.count202)
    ((eq 203).trans PrimeFourthUniversal.Compact.Row42.count203)
    ((eq 204).trans PrimeFourthUniversal.Compact.Row43.count204)
end FourthKernel.Many3
namespace FourthKernel.Many4
open PrimeFourthCover Finset
private theorem scalar (r : ℕ)
    [d : DecidablePred (fun q : ℕ => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))] :
    (@Finset.filter ℕ (fun q => 240*q+r≤340250525752 ∧ 0<240*q+r ∧ ¬OMA.S_oeis_a121571.Rep (240*q+r))
      d (Finset.range (340250525752/240+1))).card=missed r := by
  unfold missed
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem add_group (f : ℕ → ℕ)
    (h60 : f 60=108537406)
    (h61 : f 61=121428572)
    (h62 : f 62=135507846)
    (h63 : f 63=150855062)
    (h64 : f 64=167580749)
    (h65 : f 65=185810515)
    (h66 : f 66=205690908)
    (h67 : f 67=227394053)
    (h141 : f 141=108537406)
    (h142 : f 142=121428572)
    (h143 : f 143=135507846)
    (h144 : f 144=150855062)
    (h205 : f 205=108537408)
    (h206 : f 206=121428574)
    (h207 : f 207=135507848)
    (h208 : f 208=150855064)
    (h209 : f 209=167580751)
    (h210 : f 210=185810517)
    (h211 : f 211=205690910)
    (h212 : f 212=227394055)
    : (([60,61,62,63,64,65,66,67,141,142,143,144,205,206,207,208,209,210,211,212] : List ℕ).map f).sum=3121939124 := by
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,h60,h61,h62,h63,h64,h65,h66,h67,h141,h142,h143,h144,h205,h206,h207,h208,h209,h210,h211,h212,Nat.reduceAdd]

set_option maxRecDepth 16000 in
open scoped Classical in
theorem piece : OMA.R_oeis_a121571_R1_H3_R1_H1_R1.H4 := by
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  have eq (r : ℕ) : f r=missed r := @scalar r _
  change (([60,61,62,63,64,65,66,67,141,142,143,144,205,206,207,208,209,210,211,212] : List ℕ).map f).sum=3121939124
  exact add_group f
    ((eq 60).trans PrimeFourthUniversal.Compact.Row44.count60)
    ((eq 61).trans PrimeFourthUniversal.Compact.Row45.count61)
    ((eq 62).trans PrimeFourthUniversal.Compact.Row46.count62)
    ((eq 63).trans PrimeFourthUniversal.Compact.Row47.count63)
    ((eq 64).trans PrimeFourthUniversal.Compact.Row48.count64)
    ((eq 65).trans PrimeFourthUniversal.Compact.Row49.count65)
    ((eq 66).trans PrimeFourthUniversal.Compact.Row50.count66)
    ((eq 67).trans PrimeFourthUniversal.Compact.Row51.count67)
    ((eq 141).trans PrimeFourthUniversal.Compact.Row44.count141)
    ((eq 142).trans PrimeFourthUniversal.Compact.Row45.count142)
    ((eq 143).trans PrimeFourthUniversal.Compact.Row46.count143)
    ((eq 144).trans PrimeFourthUniversal.Compact.Row47.count144)
    ((eq 205).trans PrimeFourthUniversal.Compact.Row44.count205)
    ((eq 206).trans PrimeFourthUniversal.Compact.Row45.count206)
    ((eq 207).trans PrimeFourthUniversal.Compact.Row46.count207)
    ((eq 208).trans PrimeFourthUniversal.Compact.Row47.count208)
    ((eq 209).trans PrimeFourthUniversal.Compact.Row48.count209)
    ((eq 210).trans PrimeFourthUniversal.Compact.Row49.count210)
    ((eq 211).trans PrimeFourthUniversal.Compact.Row50.count211)
    ((eq 212).trans PrimeFourthUniversal.Compact.Row51.count212)
end FourthKernel.Many4
theorem FourthKernel.Many : OMA.R_oeis_a121571_R1_H3_R1.H1 := OMA.R_oeis_a121571_R1_H3_R1_H1_R1.main FourthKernel.Many1.piece FourthKernel.Many2.piece FourthKernel.Many3.piece FourthKernel.Many4.piece
