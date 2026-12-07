import CaseCommon
import LinkRules
namespace R147
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([284296399,284296508])
def s2 : Shape := mk 61 ([284296112,284296450,284296508])
def s3 : Shape := mk 119 ([284295688,284296221,284296508,144175287])
def s4 : Shape := mk 348 ([284294870,284296026,284296508,127637610,144175287])
def s5 : Shape := mk 543 ([284292466,284295403,284296508,109461193,127637805,144175287])
def s6 : Shape := mk 1166 ([284289784,284293622,284296508,89527565,109462011,127638428,144175287])
def s7 : Shape := mk 2947 ([284284922,284292721,284296508,67713369,89530164,109464415,127640209,144175287])
def s8 : Shape := mk 3848 ([284276996,284288760,284296508,45243965,67716869,89533469,109467097,127641110,144175287])
def s9 : Shape := mk 7809 ([284270560,284284795,284296508,20721193,45251426,67724135,89540112,109471959,127645071,144175287])
def s10 : Shape := mk 11774 ([284262002,284282324,284296508,0,20732619,45262657,67734743,89548939,109479885,127649036,144175287])
def s11 : Shape := mk 14245 ([284243370,284276237,284296508,0,0,20746321,45275736,67746041,89559336,109486321,127651507,144175287])
def s12 : Shape := mk 20332 ([284213213,284263692,284296508,0,0,0,20765487,45293121,67762525,89571859,109494879,127657594,144175287])
def s13 : Shape := mk 32877 ([284188399,284246080,284296508] ++ List.replicate 4 0 ++ [20795417,45322150,67787593,89592962,109513511,127670139,144175287])
def s14 : Shape := mk 50489 ([284154925,284238878,284296508] ++ List.replicate 5 0 ++ [20842058,45364830,67826308,89629206,109543668,127687751,144175287])
def s15 : Shape := mk 57691 ([284106734,284212606,284296508] ++ List.replicate 6 0 ++ [20891940,45410747,67869754,89666565,109568482,127694953,144175287])
def s16 : Shape := mk 83963 ([284072371,284190687,284296508] ++ List.replicate 7 0 ++ [20964129,45480465,67933385,89717651,109601956,127721225,144175287])
def s17 : Shape := mk 105882 ([284015961,284178243,284296508] ++ List.replicate 8 0 ++ [21055766,45566015,68006390,89773044,109650147,127743144,144175287])
def s18 : Shape := mk 118326 ([283936544,284134277,284296508] ++ List.replicate 9 0 ++ [21153760,45651464,68074227,89833679,109684510,127755588,144175287])
def s19 : Shape := mk 162292 ([283837410,284098826,284296508] ++ List.replicate 10 0 ++ [21283175,45763267,68178828,89912008,109740920,127799554,144175287])
def s20 : Shape := mk 197743 ([283666281,284035143,284296508] ++ List.replicate 11 0 ++ [21430429,45903319,68292608,90003869,109820337,127835005,144175287])
def s21 : Shape := mk 261426 ([283494122,283927697,284296508] ++ List.replicate 12 0 ++ [21634164,46080782,68448152,90146969,109919471,127898688,144175287])
def s22 : Shape := mk 368872 ([283394032,283862984,284296508] ++ List.replicate 13 0 ++ [21919073,46343772,68698698,90353549,110090600,128006134,144175287])
def s23 : Shape := mk 433585 ([283281452,283827607,284296508] ++ List.replicate 14 0 ++ [22246776,46659031,68969991,90589391,110262759,128070847,144175287])
def s24 : Shape := mk 468962 ([283162255,283750404,284296508] ++ List.replicate 15 0 ++ [22597412,46965701,69241210,90796927,110362849,128106224,144175287])
def s25 : Shape := mk 546165 ([283029056,283708410,284296508] ++ List.replicate 16 0 ++ [22981285,47314123,69525949,90974220,110475429,128183427,144175287])
def s26 : Shape := mk 588159 ([282533279,283617205,284296508] ++ List.replicate 17 0 ++ [23371701,47640856,69745236,91128794,110594626,128225421,144175287])
def s27 : Shape := mk 679364 ([281985560,283212633,284296508] ++ List.replicate 18 0 ++ [23789639,47951348,69991015,91339196,110727825,128316626,144175287])
def s28 : Shape := mk 1083936 ([281601682,283069486,284296508] ++ List.replicate 19 0 ++ [24504703,48601699,70605989,91876967,111223602,128721198,144175287])
def s29 : Shape := mk 1227083 ([281273344,282828755,284296508] ++ List.replicate 20 0 ++ [25298201,49359820,71286907,92515891,111771321,128864345,144175287])
def s30 : Shape := mk 1467814 ([280687473,282741148,284296508] ++ List.replicate 20 0 ++ [787517,26297053,50281469,72166562,93304341,112155199,129105076,144175287])
def s31 : Shape := mk 1555421 ([280076704,282242884,284296508] ++ List.replicate 21 0 ++ [1873976,27306309,51248731,73042619,93775826,112483537,129192683,144175287])
def s32 : Shape := mk 2053685 ([279598834,282130379,284296508] ++ List.replicate 22 0 ++ [3381496,28771835,52623052,74012368,94602428,113069408,129690947,144175287])
def s33 : Shape := mk 2166190 ([278823725,281765014,284296508] ++ List.replicate 23 0 ++ [4959527,30258661,53705306,74951475,95300804,113680177,129803452,144175287])
def s34 : Shape := mk 2531555 ([278114462,281355270,284296508] ++ List.replicate 24 0 ++ [6811718,31706280,55009778,76015216,96276938,114158047,130168817,144175287])
def s35 : Shape := mk 2941299 ([277323490,281055751,284296508] ++ List.replicate 25 0 ++ [8669081,33420496,56483263,77401094,97164552,114933156,130578561,144175287])
def s36 : Shape := mk 3240818 ([276286701,280564298,284296508] ++ List.replicate 26 0 ++ [10682816,35193500,58168660,78588227,98239180,115642419,130878080,144175287])
def s37 : Shape := mk 3732271 ([275546959,280018962,284296508] ++ List.replicate 27 0 ++ [12947273,37370350,59847246,80154308,99439896,116433391,131369533,144175287])
def s38 : Shape := mk 4277607 ([274279302,279824556,284296508] ++ List.replicate 28 0 ++ [15669459,39594272,61958663,81900360,100776204,117470180,131914869,144175287])
def s39 : Shape := mk 4472013 ([272970115,278751305,284296508] ++ List.replicate 29 0 ++ [18087787,41900095,63899121,83431074,102007399,118209922,132109275,144175287])
def s40 : Shape := mk 5545264 ([272239802,278515369,284296508] ++ List.replicate 30 0 ++ [21466861,44913804,66503086,85735520,103820392,119477579,133182526,144175287])
def s41 : Shape := mk 5781200 ([271486672,278020992,284296508] ++ List.replicate 30 0 ++ [522028,24716506,47753705,69043468,87784449,105323985,120786766,133418462,144175287])
def s42 : Shape := mk 6275577 ([269503418,277762239,284296508] ++ List.replicate 31 0 ++ [4266050,28050784,50788464,71586774,89782419,107127549,121517079,133912839,144175287])
def s43 : Shape := mk 6534330 ([265733692,276037738,284296508] ++ List.replicate 32 0 ++ [7859081,31344296,53590523,73843497,91844736,108116615,122270209,134171592,144175287])
def s44 : Shape := mk 8258831 ([262929032,273992513,284296508] ++ List.replicate 33 0 ++ [12877094,35870856,57571747,77630315,94558303,110594246,124253463,135896093,144175287])
def s45 : Shape := mk 10304056 ([261774511,273233078,284296508] ++ List.replicate 34 0 ++ [19448879,41897305,63403790,82389107,99081159,114622725,128023189,137941318,144175287])
def s46 : Shape := mk 11063491 ([260557604,272837992,284296508] ++ List.replicate 35 0 ++ [26234763,48488783,68922017,87671398,103869073,119151886,130827849,138700753,144175287])
def s47 : Shape := mk 11458577 ([258421145,272016171,284296508] ++ List.replicate 35 0 ++ [6984795,33221327,54402096,74599394,92854398,108793320,122351632,131982370,139095839,144175287])
def s48 : Shape := mk 12280398 ([256645699,270701533,284296508] ++ List.replicate 36 0 ++ [14793180,39956461,60901294,80604215,98600466,112814887,124327974,133199277,139917660,144175287])
def s49 : Shape := mk 13595036 ([253702710,270240725,284296508] ++ List.replicate 37 0 ++ [22842952,47770297,68220753,87664921,103936671,116105867,126859519,135335736,141232298,144175287])
def s50 : Shape := mk 14055844 ([249581594,267758544,284296508] ++ List.replicate 38 0 ++ [31117596,55550564,75742267,93461934,107688459,119098220,129456786,137111182,141693106,144175287])
def s51 : Shape := mk 16538025 ([246184825,266119609,284296508] ++ List.replicate 38 0 ++ [10643646,41380044,65554259,84021461,99695903,113162993,124177668,133714413,140054171,144175287,0])
def s52 : Shape := mk 18176960 ([242544642,264361775,284296508] ++ List.replicate 39 0 ++ [22545029,53022674,75472388,91894365,106809372,119881376,130074230,138296337,144175287,0,0])
def s53 : Shape := mk 19934794 ([240006184,262479426,284296508] ++ List.replicate 39 0 ++ [3500857,35945493,64698637,85103126,100765668,115285589,127535772,136413988,144175287,0,0,0])
def s54 : Shape := mk 21817143 ([237292746,261823317,284296508] ++ List.replicate 40 0 ++ [18783670,49503805,76211724,95856778,111124234,124822334,135757879,144175287] ++ List.replicate 4 0)
def s55 : Shape := mk 22473252 ([233787500,259765988,284296508] ++ List.replicate 40 0 ++ [1265568,32998091,61673001,87621485,106871453,121317088,133700550,144175287] ++ List.replicate 5 0)
def s56 : Shape := mk 24530581 ([231592048,258318071,284296508] ++ List.replicate 41 0 ++ [17537318,47224616,75140091,100693489,119121636,132252633,144175287] ++ List.replicate 6 0)
def s57 : Shape := mk 25978498 ([226862001,257570536,284296508] ++ List.replicate 41 0 ++ [1440653,33211760,62139623,89660012,114391589,131505098,144175287] ++ List.replicate 7 0)
def s58 : Shape := mk 26726033 ([216576059,253588024,284296508] ++ List.replicate 42 0 ++ [17862630,48874302,77407079,104105647,127522586,144175287] ++ List.replicate 8 0)
def s59 : Shape := mk 30708545 ([208305638,247284594,284296508] ++ List.replicate 43 0 ++ [37507684,68124270,95835226,121219156,144175287] ++ List.replicate 9 0)
def s60 : Shape := mk 37011975 ([205326259,245317603,284296508] ++ List.replicate 43 0 ++ [24504606,63061082,92855847,119252165,144175287] ++ List.replicate 10 0)
def s61 : Shape := mk 38978966 ([202230062,244305215,284296508] ++ List.replicate 43 0 ++ [9742248,52024995,89759650,118239777,144175287] ++ List.replicate 11 0)
def s62 : Shape := mk 39991354 ([192206363,242221406,284296508] ++ List.replicate 44 0 ++ [38275025,79735951,116155968,144175287] ++ List.replicate 12 0)
def s63 : Shape := mk 42075163 ([180540202,234281516,284296508] ++ List.replicate 44 0 ++ [19940491,68069790,108216078,144175287] ++ List.replicate 13 0)
def s64 : Shape := mk 50015053 ([170145558,230555245,284296508] ++ List.replicate 44 0 ++ [8141029,57675146,104489807,144175287] ++ List.replicate 14 0)
def s65 : Shape := mk 53741324 ([162072367,223886872,284296508] ++ List.replicate 45 0 ++ [49601955,97821434,144175287] ++ List.replicate 15 0)
def s66 : Shape := mk 60409697 ([157784552,222482054,284296508] ++ List.replicate 45 0 ++ [45314140,96416616,144175287] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([150389433,219599057,284296508] ++ List.replicate 45 0 ++ [37919021,93533619,144175287] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([139498917,215086935,284296508] ++ List.replicate 45 0 ++ [27028505,89021497,144175287] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([128054890,208708541,284296508] ++ List.replicate 45 0 ++ [15584478,82643103,144175287] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([117673181,203642908,284296508] ++ List.replicate 45 0 ++ [5202769,77577470,144175287] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([108669914,198326832,284296508] ++ List.replicate 46 0 ++ [72261394,144175287] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([99231130,194639641,284296508] ++ List.replicate 46 0 ++ [68574203,144175287] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([85385571,188888048,284296508] ++ List.replicate 46 0 ++ [62822610,144175287] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([73056752,180794082,284296508] ++ List.replicate 46 0 ++ [54728644,144175287] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([59963685,176559229,284296508] ++ List.replicate 46 0 ++ [50493791,144175287] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([39277422,167701015,284296508] ++ List.replicate 46 0 ++ [41635577,144175287] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([24979759,155872966,284296508] ++ List.replicate 46 0 ++ [29807528,144175287] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([9623574,153403352,284296508] ++ List.replicate 46 0 ++ [27337914,144175287] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,140516781,284296508] ++ List.replicate 46 0 ++ [14451343,144175287] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,137829381,284296508] ++ List.replicate 46 0 ++ [11763943,144175287] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,129540803,284296508] ++ List.replicate 46 0 ++ [3475365,144175287] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,123822944,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,114950889,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,102555299,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,96108338,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,92821285,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,86118186,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,64950017,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,49925175,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,42129700,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,25956994,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,17573427,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,4617550,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,0,284296508] ++ List.replicate 47 0 ++ [144175287] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 66 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(284296508,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 66 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 66 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 66 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 66 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 66 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 66 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 66 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 66 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 66 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 66 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 66 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 66 base 67 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 66 base 67 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 66 base 67 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 66 base 67 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 66 base 67 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 66 base 67 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 66 base 67 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 66 base 67 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 66 base 67 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 66 base 67 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 66 base 67 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 66 base 67 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 66 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 66 base 67 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 66 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 66 base 67 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 66 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 66 base 67 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 66 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 66 base 67 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 66 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 66 base 67 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 66 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 66 base 67 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 66 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 66 base 67 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 66 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 66 base 67 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 66 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 66 base 67 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 66 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 66 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 66 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 66 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 66 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 66 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 66 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 66 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 66 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 66 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 66 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 66 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 66 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 66 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 66 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 66 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 66 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 66 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 66 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 66 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 66 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 66 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 66 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 66 base 1 dd1 xx1=true ∧ validChain [(284296508,0)] xx1=true :=
  linkRules 66 base ds1 dd2 xs1 xx2 [(284296508,0)] cc1 ss1 both2
theorem compatible_data : compatible 66 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(284296508,0)] steps=true := both1.2
end R147
