import CaseCommon
import LinkRules
namespace Pure64
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([427999723,481741037])
def s2 := mk 61 ([367590087,427999774,481741037])
def s3 := mk 119 ([305775691,367590196,427999832,481741037])
def s4 := mk 348 ([241078527,305776029,367590483,428000061,481741037])
def s5 := mk 543 ([171869436,241079060,305776511,367590907,428000256,481741037])
def s6 := mk 1166 ([96282574,171870592,241080165,305777558,367591725,428000879,481741037])
def s7 := mk 2947 ([15631860,96285511,171873478,241082993,305780157,367594129,428002660,481741037])
def s8 := mk 3848 ([0,15635698,96289298,171877207,241086493,305783462,367596811,428003561,481741037])
def s9 := mk 7809 ([0,0,15643446,96296988,171884668,241093759,305790105,367601673,428007522,481741037])
def s10 := mk 11774 ([0,0,0,15655101,96308414,171895899,241104367,305798932,367609599,428011487,481741037])
def s11 := mk 14245 (List.replicate 4 0 ++ [15668998,96322116,171908978,241115665,305809329,367616035,428013958,481741037])
def s12 := mk 20332 (List.replicate 5 0 ++ [15688787,96341282,171926363,241132149,305821852,367624593,428020045,481741037])
def s13 := mk 32877 (List.replicate 6 0 ++ [15720498,96371212,171955392,241157217,305842955,367643225,428032590,481741037])
def s14 := mk 50489 (List.replicate 7 0 ++ [15768040,96417853,171998072,241195932,305879199,367673382,428050202,481741037])
def s15 := mk 57691 (List.replicate 8 0 ++ [15821883,96467735,172043989,241239378,305916558,367698196,428057404,481741037])
def s16 := mk 83963 (List.replicate 9 0 ++ [15898037,96539924,172113707,241303009,305967644,367731670,428083676,481741037])
def s17 := mk 105882 (List.replicate 10 0 ++ [15992145,96631561,172199257,241376014,306023037,367779861,428105595,481741037])
def s18 := mk 118326 (List.replicate 11 0 ++ [16096226,96729555,172284706,241443851,306083672,367814224,428118039,481741037])
def s19 := mk 162292 (List.replicate 12 0 ++ [16238186,96858970,172396509,241548452,306162001,367870634,428162005,481741037])
def s20 := mk 197743 (List.replicate 13 0 ++ [16403052,97006224,172536561,241662232,306253862,367950051,428197456,481741037])
def s21 := mk 261426 (List.replicate 14 0 ++ [16613989,97209959,172714024,241817776,306396962,368049185,428261139,481741037])
def s22 := mk 368872 (List.replicate 15 0 ++ [16925170,97494868,172977014,242068322,306603542,368220314,428368585,481741037])
def s23 := mk 433585 (List.replicate 16 0 ++ [17274792,97822571,173292273,242339615,306839384,368392473,428433298,481741037])
def s24 := mk 468962 (List.replicate 17 0 ++ [17637872,98173207,173598943,242610834,307046920,368492563,428468675,481741037])
def s25 := mk 546165 (List.replicate 18 0 ++ [18065711,98557080,173947365,242895573,307224213,368605143,428545878,481741037])
def s26 := mk 588159 (List.replicate 19 0 ++ [18491578,98947496,174274098,243114860,307378787,368724340,428587872,481741037])
def s27 := mk 679364 (List.replicate 20 0 ++ [18973199,99365434,174584590,243360639,307589189,368857539,428679077,481741037])
def s28 := mk 1083936 (List.replicate 21 0 ++ [19795709,100080498,175234941,243975613,308126960,369353316,429083649,481741037])
def s29 := mk 1227083 (List.replicate 22 0 ++ [20653920,100873996,175993062,244656531,308765884,369901035,429226796,481741037])
def s30 := mk 1467814 (List.replicate 23 0 ++ [21688149,101872848,176914711,245536186,309554334,370284913,429467527,481741037])
def s31 := mk 1555421 (List.replicate 24 0 ++ [22774608,102882104,177881973,246412243,310025819,370613251,429555134,481741037])
def s32 := mk 2053685 (List.replicate 25 0 ++ [24282128,104347630,179256294,247381992,310852421,371199122,430053398,481741037])
def s33 := mk 2166190 (List.replicate 26 0 ++ [25860159,105834456,180338548,248321099,311550797,371809891,430165903,481741037])
def s34 := mk 2531555 (List.replicate 27 0 ++ [27712350,107282075,181643020,249384840,312526931,372287761,430531268,481741037])
def s35 := mk 2941299 (List.replicate 28 0 ++ [29569713,108996291,183116505,250770718,313414545,373062870,430941012,481741037])
def s36 := mk 3240818 (List.replicate 29 0 ++ [31583448,110769295,184801902,251957851,314489173,373772133,431240531,481741037])
def s37 := mk 3732271 (List.replicate 30 0 ++ [33847905,112946145,186480488,253523932,315689889,374563105,431731984,481741037])
def s38 := mk 4277607 (List.replicate 31 0 ++ [36570091,115170067,188591905,255269984,317026197,375599894,432277320,481741037])
def s39 := mk 4472013 (List.replicate 32 0 ++ [38988419,117475890,190532363,256800698,318257392,376339636,432471726,481741037])
def s40 := mk 5545264 (List.replicate 33 0 ++ [42367493,120489599,193136328,259105144,320070385,377607293,433544977,481741037])
def s41 := mk 5781200 (List.replicate 34 0 ++ [45617138,123329500,195676710,261154073,321573978,378916480,433780913,481741037])
def s42 := mk 6275577 (List.replicate 35 0 ++ [48951416,126364259,198220016,263152043,323377542,379646793,434275290,481741037])
def s43 := mk 6534330 (List.replicate 36 0 ++ [52244928,129166318,200476739,265214360,324366608,380399923,434534043,481741037])
def s44 := mk 8258831 (List.replicate 37 0 ++ [56771488,133147542,204263557,267927927,326844239,382383177,436258544,481741037])
def s45 := mk 10304056 (List.replicate 38 0 ++ [62797937,138979585,209022349,272450783,330872718,386152903,438303769,481741037])
def s46 := mk 11063491 (List.replicate 39 0 ++ [69389415,144497812,214304640,277238697,335401879,388957563,439063204,481741037])
def s47 := mk 11458577 (List.replicate 40 0 ++ [75302728,150175189,219487640,282162944,338601625,390112084,439458290,481741037])
def s48 := mk 12280398 (List.replicate 40 0 ++ [1613389,81801926,156180010,225233708,286184511,340577967,391328991,440280111,481741037])
def s49 := mk 13595036 (List.replicate 41 0 ++ [9427225,89121385,163240716,230569913,289475491,343109512,393465450,441594749,481741037])
def s50 := mk 14055844 (List.replicate 42 0 ++ [17207492,96642899,169037729,234321701,292467844,345706779,395240896,442055557,481741037])
def s51 := mk 16538025 (List.replicate 43 0 ++ [27211187,104922093,175271698,239796235,297547292,349964406,398183885,444537738,481741037])
def s52 := mk 18176960 (List.replicate 44 0 ++ [37129316,112794997,182385167,246514618,303443854,354546330,402305001,446176673,481741037])
def s53 := mk 19934794 (List.replicate 45 0 ++ [46760054,121666300,190861384,254169014,309783612,360425280,405701770,447934507,481741037])
def s54 := mk 21817143 (List.replicate 46 0 ++ [57513706,132024866,200398129,262391121,317544911,365704398,409341953,449816856,481741037])
def s55 := mk 22473252 (List.replicate 47 0 ++ [68528381,142217720,209276345,270808529,323480138,370000690,411880411,450472965,481741037])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,80778564,153153265,219751082,278801085,329833759,374596477,414593849,452530294,481741037])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,93162026,165075919,229191555,286602623,335877463,378757832,418099095,453978211,481741037])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,105832215,175263927,237740628,293393862,340786353,383010613,420294547,454725746,481741037])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,120002735,187795512,248514379,302285264,349021646,389188577,425024594,458708258,481741037])
def s60 := mk 37011975 (List.replicate 51 0 ++ [67357782,138837750,204872693,263709211,316823987,361503040,400222054,435310536,465011688,481741037])
def s61 := mk 38978966 (List.replicate 51 0 ++ [10928227,88159788,157881922,222034516,280214925,331272372,374503508,412474987,443580957,466978679,481741037])
def s62 := mk 39991354 (List.replicate 52 0 ++ [32742621,108216348,176056133,239552618,295675698,345285228,387768829,421757796,446560336,467991067,481741037])
def s63 := mk 42075163 (List.replicate 53 0 ++ [54882990,128474368,195658044,257097200,311772363,360634358,399135447,426820984,449656533,470074876,481741037])
def s64 := mk 50015053 (List.replicate 53 0 ++ [1395556,83080900,156016169,221142516,281133755,335061383,379940866,412138525,437857071,459680232,478014766,481741037])
def s65 := mk 53741324 (List.replicate 54 0 ++ [33319737,114348972,185226912,248905342,308149046,358094162,396670215,426900883,451607041,471346393,481741037,0])
def s66 := mk 60409697 (List.replicate 55 0 ++ [71256182,150228088,219658111,282589006,337850198,381491884,418100946,447319226,469941575,481741037,0,0])
def s67 := mk 61814515 (List.replicate 55 0 ++ [25333357,108540116,186064105,254746593,313694976,362652738,404327433,439924107,467058578,481741037,0,0,0])
def s68 := mk 64697512 (List.replicate 56 0 ++ [65500288,147259130,224035584,288735560,341380513,388371284,429033591,462546456,481741037] ++ List.replicate 4 0)
def s69 := mk 69209634 (List.replicate 56 0 ++ [18114368,108731424,189742731,262536673,320933219,371611181,417589564,456168062,481741037] ++ List.replicate 5 0)
def s70 := mk 75588028 (List.replicate 57 0 ++ [67723898,157593419,234622214,301112726,357542281,407207855,451102429,481741037] ++ List.replicate 6 0)
def s71 := mk 80653661 (List.replicate 57 0 ++ [19953956,121651526,207538535,278263900,342787421,398204588,445786353,481741037] ++ List.replicate 7 0)
def s72 := mk 85969737 (List.replicate 58 0 ++ [79197660,176912718,256496297,325254671,388765804,442099162,481741037] ++ List.replicate 8 0)
def s73 := mk 89656928 (List.replicate 58 0 ++ [37961371,138146043,229557671,307174259,374920245,436347569,481741037] ++ List.replicate 9 0)
def s74 := mk 95408521 (List.replicate 59 0 ++ [102661347,196542589,285987226,362591426,428253603,481741037] ++ List.replicate 10 0)
def s75 := mk 103502487 (List.replicate 59 0 ++ [62384046,169151859,261066110,349498359,424018750,481741037] ++ List.replicate 11 0)
def s76 := mk 107737340 (List.replicate 59 0 ++ [23654198,133109411,237910233,328812096,415160536,481741037] ++ List.replicate 11 0)
def s77 := mk 116595554 (List.replicate 60 0 ++ [103237777,210725999,314514433,403332487,481741037] ++ List.replicate 11 0)
def s78 := mk 128423603 (List.replicate 60 0 ++ [76905614,192682414,299158248,400862873,481741037] ++ List.replicate 11 0)
def s79 := mk 130893217 (List.replicate 60 0 ++ [47325206,168819865,283584277,387976302,481741037] ++ List.replicate 11 0)
def s80 := mk 143779788 (List.replicate 60 0 ++ [21759314,152126028,272608299,385288902,481741037] ++ List.replicate 11 0)
def s81 := mk 146467188 (List.replicate 61 0 ++ [129247536,258601862,377000324,481741037] ++ List.replicate 11 0)
def s82 := mk 154755766 (List.replicate 61 0 ++ [102262032,244011948,371282465,481741037] ++ List.replicate 11 0)
def s83 := mk 160473625 (List.replicate 61 0 ++ [74547426,222744303,362410410,481741037] ++ List.replicate 11 0)
def s84 := mk 169345680 (List.replicate 61 0 ++ [52417822,203901752,350014820,481741037] ++ List.replicate 11 0)
def s85 := mk 181741270 (List.replicate 61 0 ++ [35980709,194167738,343567859,481741037] ++ List.replicate 11 0)
def s86 := mk 188188231 (List.replicate 61 0 ++ [4822388,184177586,340280806,481741037] ++ List.replicate 11 0)
def s87 := mk 191475284 (List.replicate 62 0 ++ [156306318,333577707,481741037] ++ List.replicate 11 0)
def s88 := mk 198178383 (List.replicate 62 0 ++ [120113307,312409538,481741037] ++ List.replicate 11 0)
def s89 := mk 219346552 (List.replicate 62 0 ++ [97292990,297384696,481741037] ++ List.replicate 11 0)
def s90 := mk 234371394 (List.replicate 62 0 ++ [73324809,289589221,481741037] ++ List.replicate 11 0)
def s91 := mk 242166869 (List.replicate 62 0 ++ [48768536,273416515,481741037] ++ List.replicate 11 0)
def s92 := mk 258339575 (List.replicate 62 0 ++ [27429092,265032948,481741037] ++ List.replicate 11 0)
def s93 := mk 266723142 (List.replicate 63 0 ++ [252077071,481741037] ++ List.replicate 11 0)
def s94 := mk 279679019 (List.replicate 63 0 ++ [224755188,481741037] ++ List.replicate 11 0)
def s95 := mk 307000902 (List.replicate 63 0 ++ [220013949,481741037] ++ List.replicate 11 0)
def s96 := mk 311742141 (List.replicate 63 0 ++ [174830391,481741037] ++ List.replicate 11 0)
def s97 := mk 356925699 (List.replicate 63 0 ++ [158730983,481741037] ++ List.replicate 11 0)
def s98 := mk 373025107 (List.replicate 63 0 ++ [130695915,481741037] ++ List.replicate 11 0)
def s99 := mk 401060175 (List.replicate 63 0 ++ [113133811,481741037] ++ List.replicate 11 0)
def s100 := mk 418622279 (List.replicate 63 0 ++ [95001152,481741037] ++ List.replicate 11 0)
def s101 := mk 436754938 (List.replicate 63 0 ++ [88828033,481741037] ++ List.replicate 11 0)
def s102 := mk 442928057 (List.replicate 63 0 ++ [69915594,481741037] ++ List.replicate 11 0)
def s103 := mk 461840496 (List.replicate 63 0 ++ [37056941,481741037] ++ List.replicate 11 0)
def s104 := mk 494699149 (List.replicate 63 0 ++ [16518510,481741037] ++ List.replicate 11 0)
def s105 := mk 515237580 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s106 := mk 536408990 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s107 := mk 543609010 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s108 := mk 565644440 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s109 := mk 588343089 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s110 := mk 603850478 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s111 := mk 611718133 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s112 := mk 660550758 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s113 := mk 703429984 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s114 := mk 712250315 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s115 := mk 730139562 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s116 := mk 757602647 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s117 := mk 785833279 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s118 := mk 795416501 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s119 := mk 854769496 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s120 := mk 875272801 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s121 := mk 906716613 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s122 := mk 949950439 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s123 := mk 1006145595 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s124 := mk 1052867449 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s125 := mk 1113536148 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s126 := mk 1163928766 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s127 := mk 1202831123 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s128 := mk 1242700611 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s129 := mk 1269825410 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s130 := mk 1325404700 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s131 := mk 1368271485 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def s132 := mk 1397421386 (List.replicate 64 0 ++ [481741037] ++ List.replicate 11 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(481741037,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
set_option maxRecDepth 14000 in
private def c2 : compatible 75 base 7 ds2 xs2=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
set_option maxRecDepth 14000 in
private def c3 : compatible 75 base 13 ds3 xs3=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
set_option maxRecDepth 14000 in
private def c4 : compatible 75 base 19 ds4 xs4=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
set_option maxRecDepth 14000 in
private def c5 : compatible 75 base 25 ds5 xs5=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
set_option maxRecDepth 14000 in
private def c6 : compatible 75 base 31 ds6 xs6=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
set_option maxRecDepth 14000 in
private def c7 : compatible 75 base 37 ds7 xs7=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
set_option maxRecDepth 14000 in
private def c8 : compatible 75 base 43 ds8 xs8=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
set_option maxRecDepth 14000 in
private def c9 : compatible 75 base 49 ds9 xs9=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
set_option maxRecDepth 14000 in
private def c10 : compatible 75 base 55 ds10 xs10=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
set_option maxRecDepth 14000 in
private def c11 : compatible 75 base 61 ds11 xs11=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
set_option maxRecDepth 14000 in
private def c12 : compatible 75 base 67 ds12 xs12=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
set_option maxRecDepth 14000 in
private def c13 : compatible 75 base 73 ds13 xs13=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
set_option maxRecDepth 14000 in
private def c14 : compatible 75 base 76 ds14 xs14=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
set_option maxRecDepth 14000 in
private def c15 : compatible 75 base 76 ds15 xs15=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
set_option maxRecDepth 14000 in
private def c16 : compatible 75 base 76 ds16 xs16=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
set_option maxRecDepth 14000 in
private def c17 : compatible 75 base 76 ds17 xs17=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
set_option maxRecDepth 14000 in
private def c18 : compatible 75 base 76 ds18 xs18=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
set_option maxRecDepth 14000 in
private def c19 : compatible 75 base 76 ds19 xs19=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
set_option maxRecDepth 14000 in
private def c20 : compatible 75 base 76 ds20 xs20=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
set_option maxRecDepth 14000 in
private def c21 : compatible 75 base 76 ds21 xs21=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 14000 in
private def c22 : compatible 75 base 76 ds22 xs22=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 75 base 76 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 75 base 76 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 75 base ds22 dd23 xs22 xx23 s126 c22 v22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 75 base 76 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 75 base ds21 dd22 xs21 xx22 s120 c21 v21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 75 base 76 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 75 base ds20 dd21 xs20 xx21 s114 c20 v20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 75 base 76 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 75 base ds19 dd20 xs19 xx20 s108 c19 v19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 75 base 76 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 75 base ds18 dd19 xs18 xx19 s102 c18 v18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 75 base 76 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 75 base ds17 dd18 xs17 xx18 s96 c17 v17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 75 base 76 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 75 base ds16 dd17 xs16 xx17 s90 c16 v16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 75 base 76 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 75 base ds15 dd16 xs15 xx16 s84 c15 v15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 75 base 76 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 75 base ds14 dd15 xs14 xx15 s78 c14 v14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 75 base 73 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 75 base ds13 dd14 xs13 xx14 s72 c13 v13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 75 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 75 base ds12 dd13 xs12 xx13 s66 c12 v12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 75 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 75 base ds11 dd12 xs11 xx12 s60 c11 v11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 75 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 75 base ds10 dd11 xs10 xx11 s54 c10 v10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 75 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 75 base ds9 dd10 xs9 xx10 s48 c9 v9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 75 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 75 base ds8 dd9 xs8 xx9 s42 c8 v8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 75 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 75 base ds7 dd8 xs7 xx8 s36 c7 v7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 75 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 75 base ds6 dd7 xs6 xx7 s30 c6 v6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 75 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 75 base ds5 dd6 xs5 xx6 s24 c5 v5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 75 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 75 base ds4 dd5 xs4 xx5 s18 c4 v4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 75 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 75 base ds3 dd4 xs3 xx4 s12 c3 v3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 75 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 75 base ds2 dd3 xs2 xx3 s6 c2 v2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(481741037,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(481741037,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(481741037,0)] steps=true := both1.2
end Pure64
