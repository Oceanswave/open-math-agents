import CaseCommon
import LinkRules
namespace R145
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([231592048,119121636])
def s2 : Shape := mk 61 ([231592048,105526661,119121636])
def s3 : Shape := mk 119 ([231592048,91470936,105526719,119121636])
def s4 : Shape := mk 348 ([231592048,74933259,91471223,105526948,119121636])
def s5 : Shape := mk 543 ([231592048,56756842,74933741,91471647,105527143,119121636])
def s6 : Shape := mk 1166 ([231592048,36823214,56757947,74934788,91472465,105527766,119121636])
def s7 : Shape := mk 2947 ([231592048,15009018,36826100,56760775,74937387,91474869,105529547,119121636])
def s8 : Shape := mk 3848 ([231592048,0,15012805,36829829,56764275,74940692,91477551,105530448,119121636])
def s9 : Shape := mk 7809 ([231592048,0,0,15020495,36837290,56771541,74947335,91482413,105534409,119121636])
def s10 : Shape := mk 11774 ([231592048,0,0,0,15031921,36848521,56782149,74956162,91490339,105538374,119121636])
def s11 : Shape := mk 14245 ([231592048] ++ List.replicate 4 0 ++ [15045623,36861600,56793447,74966559,91496775,105540845,119121636])
def s12 : Shape := mk 20332 ([231592048] ++ List.replicate 5 0 ++ [15064789,36878985,56809931,74979082,91505333,105546932,119121636])
def s13 : Shape := mk 32877 ([231592048] ++ List.replicate 6 0 ++ [15094719,36908014,56834999,75000185,91523965,105559477,119121636])
def s14 : Shape := mk 50489 ([231592048] ++ List.replicate 7 0 ++ [15141360,36950694,56873714,75036429,91554122,105577089,119121636])
def s15 : Shape := mk 57691 ([231592048] ++ List.replicate 8 0 ++ [15191242,36996611,56917160,75073788,91578936,105584291,119121636])
def s16 : Shape := mk 83963 ([231592048] ++ List.replicate 9 0 ++ [15263431,37066329,56980791,75124874,91612410,105610563,119121636])
def s17 : Shape := mk 105882 ([231592048] ++ List.replicate 10 0 ++ [15355068,37151879,57053796,75180267,91660601,105632482,119121636])
def s18 : Shape := mk 118326 ([231592048] ++ List.replicate 11 0 ++ [15453062,37237328,57121633,75240902,91694964,105644926,119121636])
def s19 : Shape := mk 162292 ([231592048] ++ List.replicate 12 0 ++ [15582477,37349131,57226234,75319231,91751374,105688892,119121636])
def s20 : Shape := mk 197743 ([231592048] ++ List.replicate 13 0 ++ [15729731,37489183,57340014,75411092,91830791,105724343,119121636])
def s21 : Shape := mk 261426 ([231592048] ++ List.replicate 14 0 ++ [15933466,37666646,57495558,75554192,91929925,105788026,119121636])
def s22 : Shape := mk 368872 ([231592048] ++ List.replicate 15 0 ++ [16218375,37929636,57746104,75760772,92101054,105895472,119121636])
def s23 : Shape := mk 433585 ([231592048] ++ List.replicate 16 0 ++ [16546078,38244895,58017397,75996614,92273213,105960185,119121636])
def s24 : Shape := mk 468962 ([231592048] ++ List.replicate 17 0 ++ [16896714,38551565,58288616,76204150,92373303,105995562,119121636])
def s25 : Shape := mk 546165 ([231592048] ++ List.replicate 18 0 ++ [17280587,38899987,58573355,76381443,92485883,106072765,119121636])
def s26 : Shape := mk 588159 ([231592048] ++ List.replicate 19 0 ++ [17671003,39226720,58792642,76536017,92605080,106114759,119121636])
def s27 : Shape := mk 679364 ([231592048] ++ List.replicate 20 0 ++ [18088941,39537212,59038421,76746419,92738279,106205964,119121636])
def s28 : Shape := mk 1083936 ([231592048] ++ List.replicate 21 0 ++ [18804005,40187563,59653395,77284190,93234056,106610536,119121636])
def s29 : Shape := mk 1227083 ([231592048] ++ List.replicate 22 0 ++ [19597503,40945684,60334313,77923114,93781775,106753683,119121636])
def s30 : Shape := mk 1467814 ([231592048] ++ List.replicate 23 0 ++ [20596355,41867333,61213968,78711564,94165653,106994414,119121636])
def s31 : Shape := mk 1555421 ([231592048] ++ List.replicate 24 0 ++ [21605611,42834595,62090025,79183049,94493991,107082021,119121636])
def s32 : Shape := mk 2053685 ([231592048] ++ List.replicate 24 0 ++ [1186044,23071137,44208916,63059774,80009651,95079862,107580285,119121636])
def s33 : Shape := mk 2166190 ([231592048] ++ List.replicate 25 0 ++ [2764075,24557963,45291170,63998881,80708027,95690631,107692790,119121636])
def s34 : Shape := mk 2531555 ([231592048] ++ List.replicate 26 0 ++ [4616266,26005582,46595642,65062622,81684161,96168501,108058155,119121636])
def s35 : Shape := mk 2941299 ([231592048] ++ List.replicate 27 0 ++ [6473629,27719798,48069127,66448500,82571775,96943610,108467899,119121636])
def s36 : Shape := mk 3240818 ([231592048] ++ List.replicate 28 0 ++ [8487364,29492802,49754524,67635633,83646403,97652873,108767418,119121636])
def s37 : Shape := mk 3732271 ([231592048] ++ List.replicate 29 0 ++ [10751821,31669652,51433110,69201714,84847119,98443845,109258871,119121636])
def s38 : Shape := mk 4277607 ([231592048] ++ List.replicate 30 0 ++ [13474007,33893574,53544527,70947766,86183427,99480634,109804207,119121636])
def s39 : Shape := mk 4472013 ([231592048] ++ List.replicate 31 0 ++ [15892335,36199397,55484985,72478480,87414622,100220376,109998613,119121636])
def s40 : Shape := mk 5545264 ([231592048] ++ List.replicate 32 0 ++ [19271409,39213106,58088950,74782926,89227615,101488033,111071864,119121636])
def s41 : Shape := mk 5781200 ([231592048] ++ List.replicate 32 0 ++ [522028,22521054,42053007,60629332,76831855,90731208,102797220,111307800,119121636])
def s42 : Shape := mk 6275577 ([231592048] ++ List.replicate 33 0 ++ [4266050,25855332,45087766,63172638,78829825,92534772,103527533,111802177,119121636])
def s43 : Shape := mk 6534330 ([231592048] ++ List.replicate 34 0 ++ [7859081,29148844,47889825,65429361,80892142,93523838,104280663,112060930,119121636])
def s44 : Shape := mk 8258831 ([231592048] ++ List.replicate 35 0 ++ [12877094,33675404,51871049,69216179,83605709,96001469,106263917,113785431,119121636])
def s45 : Shape := mk 10304056 ([231592048] ++ List.replicate 36 0 ++ [19448879,39701853,57703092,73974971,88128565,100029948,110033643,115830656,119121636])
def s46 : Shape := mk 11063491 ([231592048] ++ List.replicate 36 0 ++ [4533872,26234763,46293331,63221319,79257262,92916479,104559109,112838303,116590091,119121636])
def s47 : Shape := mk 11458577 ([231592048] ++ List.replicate 37 0 ++ [11714842,33221327,52206644,68898696,84440262,97840726,107758855,113992824,116985177,119121636])
def s48 : Shape := mk 12280398 ([231592048] ++ List.replicate 38 0 ++ [19523227,39956461,58705842,74903517,90186330,101862293,109735197,115209731,117806998,119121636])
def s49 : Shape := mk 13595036 ([231592048] ++ List.replicate 38 0 ++ [6392230,27572999,47770297,66025301,81964223,95522535,105153273,112266742,117346190,119121636,0])
def s50 : Shape := mk 14055844 ([231592048] ++ List.replicate 39 0 ++ [14902810,35847643,55550564,73546815,87761236,99274323,108145626,114864009,119121636,0,0])
def s51 : Shape := mk 16538025 ([231592048] ++ List.replicate 39 0 ++ [732290,25659635,46110091,65554259,81826009,93995205,104748857,113225074,119121636,0,0,0])
def s52 : Shape := mk 18176960 ([231592048] ++ List.replicate 40 0 ++ [13128050,37561018,57752721,75472388,89698913,101108674,111467240,119121636] ++ List.replicate 4 0)
def s53 : Shape := mk 19934794 ([231592048] ++ List.replicate 41 0 ++ [26787267,50961482,69428684,85103126,98570216,109584891,119121636] ++ List.replicate 5 0)
def s54 : Shape := mk 21817143 ([231592048] ++ List.replicate 41 0 ++ [11592435,42070080,64519794,80941771,95856778,108928782,119121636] ++ List.replicate 6 0)
def s55 : Shape := mk 22473252 ([231592048] ++ List.replicate 42 0 ++ [27531357,56284501,76688990,92351532,106871453,119121636] ++ List.replicate 7 0)
def s56 : Shape := mk 24530581 ([231592048] ++ List.replicate 42 0 ++ [13082972,43803107,70511026,90156080,105423536,119121636] ++ List.replicate 8 0)
def s57 : Shape := mk 25978498 ([231592048] ++ List.replicate 43 0 ++ [30802639,59477549,85426033,104676001,119121636] ++ List.replicate 9 0)
def s58 : Shape := mk 26726033 ([231592048] ++ List.replicate 43 0 ++ [17537318,47224616,75140091,100693489,119121636] ++ List.replicate 10 0)
def s59 : Shape := mk 30708545 ([231592048] ++ List.replicate 43 0 ++ [6170700,37941807,66869670,94390059,119121636] ++ List.replicate 11 0)
def s60 : Shape := mk 37011975 ([231592048] ++ List.replicate 44 0 ++ [32878619,63890291,92423068,119121636] ++ List.replicate 12 0)
def s61 : Shape := mk 38978966 ([231592048] ++ List.replicate 44 0 ++ [21842532,60794094,91410680,119121636] ++ List.replicate 13 0)
def s62 : Shape := mk 39991354 ([231592048] ++ List.replicate 44 0 ++ [8092562,50770395,89326871,119121636] ++ List.replicate 14 0)
def s63 : Shape := mk 42075163 ([231592048] ++ List.replicate 45 0 ++ [39104234,81386981,119121636] ++ List.replicate 15 0)
def s64 : Shape := mk 50015053 ([231592048] ++ List.replicate 45 0 ++ [28709590,77660710,119121636] ++ List.replicate 16 0)
def s65 : Shape := mk 53741324 ([231592048] ++ List.replicate 45 0 ++ [20636399,70992337,119121636] ++ List.replicate 16 0)
def s66 : Shape := mk 60409697 ([231592048] ++ List.replicate 45 0 ++ [16348584,69587519,119121636] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([231592048] ++ List.replicate 45 0 ++ [8953465,66704522,119121636] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([231592048] ++ List.replicate 46 0 ++ [62192400,119121636] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([231592048] ++ List.replicate 46 0 ++ [55814006,119121636] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([231592048] ++ List.replicate 46 0 ++ [50748373,119121636] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([231592048] ++ List.replicate 46 0 ++ [45432297,119121636] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([231592048] ++ List.replicate 46 0 ++ [41745106,119121636] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([231592048] ++ List.replicate 46 0 ++ [35993513,119121636] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([231592048] ++ List.replicate 46 0 ++ [27899547,119121636] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([231592048] ++ List.replicate 46 0 ++ [23664694,119121636] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([231592048] ++ List.replicate 46 0 ++ [14806480,119121636] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([231592048] ++ List.replicate 46 0 ++ [2978431,119121636] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([231592048] ++ List.replicate 46 0 ++ [508817,119121636] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([231592048] ++ List.replicate 47 0 ++ [119121636] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 64 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(231592048,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 64 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 64 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 64 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 64 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 64 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 64 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 64 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 64 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 64 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 64 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 64 base 65 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 64 base 65 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 64 base 65 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 64 base 65 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 64 base 65 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 64 base 65 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 64 base 65 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 64 base 65 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 64 base 65 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 64 base 65 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 64 base 65 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 64 base 65 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 64 base 65 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 64 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 64 base 65 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 64 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 64 base 65 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 64 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 64 base 65 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 64 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 64 base 65 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 64 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 64 base 65 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 64 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 64 base 65 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 64 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 64 base 65 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 64 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 64 base 65 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 64 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 64 base 65 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 64 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 64 base 65 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 64 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 64 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 64 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 64 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 64 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 64 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 64 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 64 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 64 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 64 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 64 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 64 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 64 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 64 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 64 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 64 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 64 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 64 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 64 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 64 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 64 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 64 base 1 dd1 xx1=true ∧ validChain [(231592048,0)] xx1=true :=
  linkRules 64 base ds1 dd2 xs1 xx2 [(231592048,0)] cc1 ss1 both2
theorem compatible_data : compatible 64 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(231592048,0)] steps=true := both1.2
end R145
