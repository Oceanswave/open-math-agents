import CaseCommon
import LinkRules
namespace Pure62
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007, 1107161744, 1196818672, 1292227193, 1395729680]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(inputs.map fun v => d-v))
def s1 := mk 10 ([356129435,398204588])
def s2 := mk 61 ([306114443,356129486,398204588])
def s3 := mk 119 ([252373238,306114552,356129544,398204588])
def s4 := mk 348 ([191963889,252373576,306114839,356129773,398204588])
def s5 := mk 543 ([130149917,191964422,252374058,306115263,356129968,398204588])
def s6 := mk 1166 ([65453571,130151073,191965527,252375105,306116081,356130591,398204588])
def s7 := mk 2947 ([0,65456508,130153959,191968355,252377704,306118485,356132372,398204588])
def s8 := mk 3848 ([0,0,65460295,130157688,191971855,252381009,306121167,356133273,398204588])
def s9 := mk 7809 ([0,0,0,65467985,130165149,191979121,252387652,306126029,356137234,398204588])
def s10 := mk 11774 (List.replicate 4 0 ++ [65479411,130176380,191989729,252396479,306133955,356141199,398204588])
def s11 := mk 14245 (List.replicate 5 0 ++ [65493113,130189459,192001027,252406876,306140391,356143670,398204588])
def s12 := mk 20332 (List.replicate 6 0 ++ [65512279,130206844,192017511,252419399,306148949,356149757,398204588])
def s13 := mk 32877 (List.replicate 7 0 ++ [65542209,130235873,192042579,252440502,306167581,356162302,398204588])
def s14 := mk 50489 (List.replicate 8 0 ++ [65588850,130278553,192081294,252476746,306197738,356179914,398204588])
def s15 := mk 57691 (List.replicate 9 0 ++ [65638732,130324470,192124740,252514105,306222552,356187116,398204588])
def s16 := mk 83963 (List.replicate 10 0 ++ [65710921,130394188,192188371,252565191,306256026,356213388,398204588])
def s17 := mk 105882 (List.replicate 11 0 ++ [65802558,130479738,192261376,252620584,306304217,356235307,398204588])
def s18 := mk 118326 (List.replicate 12 0 ++ [65900552,130565187,192329213,252681219,306338580,356247751,398204588])
def s19 := mk 162292 (List.replicate 13 0 ++ [66029967,130676990,192433814,252759548,306394990,356291717,398204588])
def s20 := mk 197743 (List.replicate 14 0 ++ [66177221,130817042,192547594,252851409,306474407,356327168,398204588])
def s21 := mk 261426 (List.replicate 15 0 ++ [66380956,130994505,192703138,252994509,306573541,356390851,398204588])
def s22 := mk 368872 (List.replicate 16 0 ++ [66665865,131257495,192953684,253201089,306744670,356498297,398204588])
def s23 := mk 433585 (List.replicate 17 0 ++ [66993568,131572754,193224977,253436931,306916829,356563010,398204588])
def s24 := mk 468962 (List.replicate 18 0 ++ [67344204,131879424,193496196,253644467,307016919,356598387,398204588])
def s25 := mk 546165 (List.replicate 19 0 ++ [67728077,132227846,193780935,253821760,307129499,356675590,398204588])
def s26 := mk 588159 (List.replicate 20 0 ++ [68118493,132554579,194000222,253976334,307248696,356717584,398204588])
def s27 := mk 679364 (List.replicate 21 0 ++ [68536431,132865071,194246001,254186736,307381895,356808789,398204588])
def s28 := mk 1083936 (List.replicate 21 0 ++ [410733,69251495,133515422,194860975,254724507,307877672,357213361,398204588])
def s29 := mk 1227083 (List.replicate 22 0 ++ [1268944,70044993,134273543,195541893,255363431,308425391,357356508,398204588])
def s30 := mk 1467814 (List.replicate 23 0 ++ [2303173,71043845,135195192,196421548,256151881,308809269,357597239,398204588])
def s31 := mk 1555421 (List.replicate 24 0 ++ [3389632,72053101,136162454,197297605,256623366,309137607,357684846,398204588])
def s32 := mk 2053685 (List.replicate 25 0 ++ [4897152,73518627,137536775,198267354,257449968,309723478,358183110,398204588])
def s33 := mk 2166190 (List.replicate 26 0 ++ [6475183,75005453,138619029,199206461,258148344,310334247,358295615,398204588])
def s34 := mk 2531555 (List.replicate 27 0 ++ [8327374,76453072,139923501,200270202,259124478,310812117,358660980,398204588])
def s35 := mk 2941299 (List.replicate 28 0 ++ [10184737,78167288,141396986,201656080,260012092,311587226,359070724,398204588])
def s36 := mk 3240818 (List.replicate 29 0 ++ [12198472,79940292,143082383,202843213,261086720,312296489,359370243,398204588])
def s37 := mk 3732271 (List.replicate 30 0 ++ [14462929,82117142,144760969,204409294,262287436,313087461,359861696,398204588])
def s38 := mk 4277607 (List.replicate 31 0 ++ [17185115,84341064,146872386,206155346,263623744,314124250,360407032,398204588])
def s39 := mk 4472013 (List.replicate 32 0 ++ [19603443,86646887,148812844,207686060,264854939,314863992,360601438,398204588])
def s40 := mk 5545264 (List.replicate 33 0 ++ [22982517,89660596,151416809,209990506,266667932,316131649,361674689,398204588])
def s41 := mk 5781200 (List.replicate 34 0 ++ [26232162,92500497,153957191,212039435,268171525,317440836,361910625,398204588])
def s42 := mk 6275577 (List.replicate 35 0 ++ [29566440,95535256,156500497,214037405,269975089,318171149,362405002,398204588])
def s43 := mk 6534330 (List.replicate 36 0 ++ [32859952,98337315,158757220,216099722,270964155,318924279,362663755,398204588])
def s44 := mk 8258831 (List.replicate 37 0 ++ [37386512,102318539,162544038,218813289,273441786,320907533,364388256,398204588])
def s45 := mk 10304056 (List.replicate 38 0 ++ [43412961,108150582,167302830,223336145,277470265,324677259,366433481,398204588])
def s46 := mk 11063491 (List.replicate 39 0 ++ [50004439,113668809,172585121,228124059,281999426,327481919,367192916,398204588])
def s47 := mk 11458577 (List.replicate 40 0 ++ [55917752,119346186,177768121,233048306,285199172,328636440,367588002,398204588])
def s48 := mk 12280398 (List.replicate 41 0 ++ [62416950,125351007,183514189,237069873,287175514,329853347,368409823,398204588])
def s49 := mk 13595036 (List.replicate 41 0 ++ [423958,69736409,132411713,188850394,240360853,289707059,331989806,369724461,398204588])
def s50 := mk 14055844 (List.replicate 42 0 ++ [8204225,77257923,138208726,192602182,243353206,292304326,333765252,370185269,398204588])
def s51 := mk 16538025 (List.replicate 43 0 ++ [18207920,85537117,144442695,198076716,248432654,296561953,336708241,372667450,398204588])
def s52 := mk 18176960 (List.replicate 44 0 ++ [28126049,93410021,151556164,204795099,254329216,301143877,340829357,374306385,398204588])
def s53 := mk 19934794 (List.replicate 45 0 ++ [37756787,102281324,160032381,212449495,260668974,307022827,344226126,376064219,398204588])
def s54 := mk 21817143 (List.replicate 46 0 ++ [48510439,112639890,169569126,220671602,268430273,312301945,347866309,377946568,398204588])
def s55 := mk 22473252 (List.replicate 47 0 ++ [59525114,122832744,178447342,229089010,274365500,316598237,350404767,378602677,398204588])
def s56 := mk 24530581 (List.replicate 47 0 ++ [3402034,71775297,133768289,188922079,237081566,280719121,321194024,353118205,380660006,398204588])
def s57 := mk 25978498 (List.replicate 48 0 ++ [17100134,84158759,145690943,198362552,244883104,286762825,325355379,356623451,382107923,398204588])
def s58 := mk 26726033 (List.replicate 49 0 ++ [30231131,96828948,155878951,206911625,251674343,291671715,329608160,358818903,382855458,398204588])
def s59 := mk 30708545 (List.replicate 50 0 ++ [46883832,110999468,168410536,217685376,260565745,299907008,335786124,363548950,386837970,398204588])
def s60 := mk 37011975 (List.replicate 51 0 ++ [67357782,129834483,185487717,232880208,275104468,312388402,346819601,373834892,393141400,398204588])
def s61 := mk 38978966 (List.replicate 51 0 ++ [20367011,88159788,148878655,202649540,249385922,289552853,325388870,359072534,382105313,395108391,398204588])
def s62 := mk 39991354 (List.replicate 52 0 ++ [42181405,108216348,167052866,220167642,264846695,303565709,338654191,368355343,385084692,396120779,398204588])
def s63 := mk 42075163 (List.replicate 53 0 ++ [64321774,128474368,186654777,237712224,280943360,318914839,350020809,373418531,388180889,398204588,0])
def s64 := mk 50015053 (List.replicate 53 0 ++ [24679899,92519684,156016169,212139249,261748779,304232380,338221347,363023887,384454618,398204588,0,0])
def s65 := mk 53741324 (List.replicate 54 0 ++ [56604080,123787756,185226912,239902075,288764070,327265159,354950696,377786245,398204588,0,0,0])
def s66 := mk 60409697 (List.replicate 54 0 ++ [21605256,94540525,159666872,219658111,273585739,318465222,350662881,376381427,398204588] ++ List.replicate 4 0)
def s67 := mk 61814515 (List.replicate 55 0 ++ [60946519,131824459,195502889,254746593,304691709,343267762,373498430,398204588] ++ List.replicate 5 0)
def s68 := mk 64697512 (List.replicate 55 0 ++ [22141544,101113450,170543473,233474368,288735560,332377246,368986308,398204588] ++ List.replicate 6 0)
def s69 := mk 69209634 (List.replicate 56 0 ++ [66820597,144344586,213027074,271975457,320933219,362607914,398204588] ++ List.replicate 7 0)
def s70 := mk 75588028 (List.replicate 56 0 ++ [34671285,116430127,193206581,257906557,310551510,357542281,398204588] ++ List.replicate 8 0)
def s71 := mk 80653661 (List.replicate 57 0 ++ [89346448,170357755,243151697,301548243,352226205,398204588] ++ List.replicate 9 0)
def s72 := mk 85969737 (List.replicate 57 0 ++ [58720631,148590152,225618947,292109459,348539014,398204588] ++ List.replicate 10 0)
def s73 := mk 89656928 (List.replicate 57 0 ++ [19953956,121651526,207538535,278263900,342787421,398204588] ++ List.replicate 11 0)
def s74 := mk 95408521 (List.replicate 58 0 ++ [88636444,186351502,265935081,334693455,398204588] ++ List.replicate 12 0)
def s75 := mk 103502487 (List.replicate 58 0 ++ [61245714,161430386,252842014,330458602,398204588] ++ List.replicate 13 0)
def s76 := mk 107737340 (List.replicate 58 0 ++ [25203266,138274509,232155751,321600388,398204588] ++ List.replicate 13 0)
def s77 := mk 116595554 (List.replicate 59 0 ++ [111090275,217858088,309772339,398204588] ++ List.replicate 13 0)
def s78 := mk 128423603 (List.replicate 59 0 ++ [93046690,202501903,307302725,398204588] ++ List.replicate 13 0)
def s79 := mk 130893217 (List.replicate 59 0 ++ [69184141,186927932,294416154,398204588] ++ List.replicate 13 0)
def s80 := mk 143779788 (List.replicate 59 0 ++ [52490304,175951954,291728754,398204588] ++ List.replicate 13 0)
def s81 := mk 146467188 (List.replicate 59 0 ++ [29611812,161945517,283440176,398204588] ++ List.replicate 13 0)
def s82 := mk 154755766 (List.replicate 59 0 ++ [2626308,147355603,277722317,398204588] ++ List.replicate 13 0)
def s83 := mk 160473625 (List.replicate 60 0 ++ [126087958,268850262,398204588] ++ List.replicate 13 0)
def s84 := mk 169345680 (List.replicate 60 0 ++ [107245407,256454672,398204588] ++ List.replicate 13 0)
def s85 := mk 181741270 (List.replicate 60 0 ++ [97511393,250007711,398204588] ++ List.replicate 13 0)
def s86 := mk 188188231 (List.replicate 60 0 ++ [87521241,246720658,398204588] ++ List.replicate 13 0)
def s87 := mk 191475284 (List.replicate 60 0 ++ [59649973,240017559,398204588] ++ List.replicate 13 0)
def s88 := mk 198178383 (List.replicate 60 0 ++ [23456962,218849390,398204588] ++ List.replicate 13 0)
def s89 := mk 219346552 (List.replicate 60 0 ++ [636645,203824548,398204588] ++ List.replicate 13 0)
def s90 := mk 234371394 (List.replicate 61 0 ++ [196029073,398204588] ++ List.replicate 13 0)
def s91 := mk 242166869 (List.replicate 61 0 ++ [179856367,398204588] ++ List.replicate 13 0)
def s92 := mk 258339575 (List.replicate 61 0 ++ [171472800,398204588] ++ List.replicate 13 0)
def s93 := mk 266723142 (List.replicate 61 0 ++ [158516923,398204588] ++ List.replicate 13 0)
def s94 := mk 279679019 (List.replicate 61 0 ++ [131195040,398204588] ++ List.replicate 13 0)
def s95 := mk 307000902 (List.replicate 61 0 ++ [126453801,398204588] ++ List.replicate 13 0)
def s96 := mk 311742141 (List.replicate 61 0 ++ [81270243,398204588] ++ List.replicate 13 0)
def s97 := mk 356925699 (List.replicate 61 0 ++ [65170835,398204588] ++ List.replicate 13 0)
def s98 := mk 373025107 (List.replicate 61 0 ++ [37135767,398204588] ++ List.replicate 13 0)
def s99 := mk 401060175 (List.replicate 61 0 ++ [19573663,398204588] ++ List.replicate 13 0)
def s100 := mk 418622279 (List.replicate 61 0 ++ [1441004,398204588] ++ List.replicate 13 0)
def s101 := mk 436754938 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s102 := mk 442928057 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s103 := mk 461840496 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s104 := mk 494699149 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s105 := mk 515237580 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s106 := mk 536408990 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s107 := mk 543609010 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s108 := mk 565644440 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s109 := mk 588343089 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s110 := mk 603850478 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s111 := mk 611718133 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s112 := mk 660550758 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s113 := mk 703429984 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s114 := mk 712250315 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s115 := mk 730139562 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s116 := mk 757602647 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s117 := mk 785833279 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s118 := mk 795416501 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s119 := mk 854769496 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s120 := mk 875272801 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s121 := mk 906716613 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s122 := mk 949950439 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s123 := mk 1006145595 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s124 := mk 1052867449 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s125 := mk 1113536148 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s126 := mk 1163928766 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s127 := mk 1202831123 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s128 := mk 1242700611 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s129 := mk 1269825410 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s130 := mk 1325404700 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s131 := mk 1368271485 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def s132 := mk 1397421386 (List.replicate 62 0 ++ [398204588] ++ List.replicate 13 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
set_option maxRecDepth 14000 in
private def c1 : compatible 75 base 1 ds1 xs1=true := by decide +kernel
set_option maxRecDepth 14000 in
private def v1 : validChain [(398204588,0)] xs1=true := by decide +kernel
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
private theorem both1 : compatible 75 base 1 dd1 xx1=true ∧ validChain [(398204588,0)] xx1=true :=
  linkRules 75 base ds1 dd2 xs1 xx2 [(398204588,0)] c1 v1 both2
theorem aligned : compatible 75 base 1 inputs steps=true := both1.1
theorem safe : validChain [(398204588,0)] steps=true := both1.2
end Pure62
