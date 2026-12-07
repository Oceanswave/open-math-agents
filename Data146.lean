import CaseCommon
import LinkRules
namespace R146
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([257570485,257570536])
def s2 : Shape := mk 61 ([257570427,257570536,131505098])
def s3 : Shape := mk 119 ([257570198,257570536,117449373,131505098])
def s4 : Shape := mk 348 ([257570003,257570536,100911696,117449602,131505098])
def s5 : Shape := mk 543 ([257569380,257570536,82735279,100912120,117449797,131505098])
def s6 : Shape := mk 1166 ([257567599,257570536,62801651,82736326,100912938,117450420,131505098])
def s7 : Shape := mk 2947 ([257566698,257570536,40987455,62804479,82738925,100915342,117452201,131505098])
def s8 : Shape := mk 3848 ([257562737,257570536,18518051,40991184,62807979,82742230,100918024,117453102,131505098])
def s9 : Shape := mk 7809 ([257558772,257570536,0,18525741,40998645,62815245,82748873,100922886,117457063,131505098])
def s10 : Shape := mk 11774 ([257556301,257570536,0,0,18537167,41009876,62825853,82757700,100930812,117461028,131505098])
def s11 : Shape := mk 14245 ([257550214,257570536,0,0,0,18550869,41022955,62837151,82768097,100937248,117463499,131505098])
def s12 : Shape := mk 20332 ([257537669,257570536] ++ List.replicate 4 0 ++ [18570035,41040340,62853635,82780620,100945806,117469586,131505098])
def s13 : Shape := mk 32877 ([257520057,257570536] ++ List.replicate 5 0 ++ [18599965,41069369,62878703,82801723,100964438,117482131,131505098])
def s14 : Shape := mk 50489 ([257512855,257570536] ++ List.replicate 6 0 ++ [18646606,41112049,62917418,82837967,100994595,117499743,131505098])
def s15 : Shape := mk 57691 ([257486583,257570536] ++ List.replicate 7 0 ++ [18696488,41157966,62960864,82875326,101019409,117506945,131505098])
def s16 : Shape := mk 83963 ([257464664,257570536] ++ List.replicate 8 0 ++ [18768677,41227684,63024495,82926412,101052883,117533217,131505098])
def s17 : Shape := mk 105882 ([257452220,257570536] ++ List.replicate 9 0 ++ [18860314,41313234,63097500,82981805,101101074,117555136,131505098])
def s18 : Shape := mk 118326 ([257408254,257570536] ++ List.replicate 10 0 ++ [18958308,41398683,63165337,83042440,101135437,117567580,131505098])
def s19 : Shape := mk 162292 ([257372803,257570536] ++ List.replicate 11 0 ++ [19087723,41510486,63269938,83120769,101191847,117611546,131505098])
def s20 : Shape := mk 197743 ([257309120,257570536] ++ List.replicate 12 0 ++ [19234977,41650538,63383718,83212630,101271264,117646997,131505098])
def s21 : Shape := mk 261426 ([257201674,257570536] ++ List.replicate 13 0 ++ [19438712,41828001,63539262,83355730,101370398,117710680,131505098])
def s22 : Shape := mk 368872 ([257136961,257570536] ++ List.replicate 14 0 ++ [19723621,42090991,63789808,83562310,101541527,117818126,131505098])
def s23 : Shape := mk 433585 ([257101584,257570536] ++ List.replicate 15 0 ++ [20051324,42406250,64061101,83798152,101713686,117882839,131505098])
def s24 : Shape := mk 468962 ([257024381,257570536] ++ List.replicate 16 0 ++ [20401960,42712920,64332320,84005688,101813776,117918216,131505098])
def s25 : Shape := mk 546165 ([256982387,257570536] ++ List.replicate 17 0 ++ [20785833,43061342,64617059,84182981,101926356,117995419,131505098])
def s26 : Shape := mk 588159 ([256891182,257570536] ++ List.replicate 18 0 ++ [21176249,43388075,64836346,84337555,102045553,118037413,131505098])
def s27 : Shape := mk 679364 ([256486610,257570536] ++ List.replicate 19 0 ++ [21594187,43698567,65082125,84547957,102178752,118128618,131505098])
def s28 : Shape := mk 1083936 ([256343463,257570536] ++ List.replicate 20 0 ++ [22309251,44348918,65697099,85085728,102674529,118533190,131505098])
def s29 : Shape := mk 1227083 ([256102732,257570536] ++ List.replicate 21 0 ++ [23102749,45107039,66378017,85724652,103222248,118676337,131505098])
def s30 : Shape := mk 1467814 ([256015125,257570536] ++ List.replicate 21 0 ++ [39982,24101601,46028688,67257672,86513102,103606126,118917068,131505098])
def s31 : Shape := mk 1555421 ([255516861,257570536] ++ List.replicate 22 0 ++ [1126441,25110857,46995950,68133729,86984587,103934464,119004675,131505098])
def s32 : Shape := mk 2053685 ([255404356,257570536] ++ List.replicate 23 0 ++ [2633961,26576383,48370271,69103478,87811189,104520335,119502939,131505098])
def s33 : Shape := mk 2166190 ([255038991,257570536] ++ List.replicate 24 0 ++ [4211992,28063209,49452525,70042585,88509565,105131104,119615444,131505098])
def s34 : Shape := mk 2531555 ([254629247,257570536] ++ List.replicate 25 0 ++ [6064183,29510828,50756997,71106326,89485699,105608974,119980809,131505098])
def s35 : Shape := mk 2941299 ([254329728,257570536] ++ List.replicate 26 0 ++ [7921546,31225044,52230482,72492204,90373313,106384083,120390553,131505098])
def s36 : Shape := mk 3240818 ([253838275,257570536] ++ List.replicate 27 0 ++ [9935281,32998048,53915879,73679337,91447941,107093346,120690072,131505098])
def s37 : Shape := mk 3732271 ([253292939,257570536] ++ List.replicate 28 0 ++ [12199738,35174898,55594465,75245418,92648657,107884318,121181525,131505098])
def s38 : Shape := mk 4277607 ([253098533,257570536] ++ List.replicate 29 0 ++ [14921924,37398820,57705882,76991470,93984965,108921107,121726861,131505098])
def s39 : Shape := mk 4472013 ([252025282,257570536] ++ List.replicate 30 0 ++ [17340252,39704643,59646340,78522184,95216160,109660849,121921267,131505098])
def s40 : Shape := mk 5545264 ([251789346,257570536] ++ List.replicate 31 0 ++ [20719326,42718352,62250305,80826630,97029153,110928506,122994518,131505098])
def s41 : Shape := mk 5781200 ([251294969,257570536] ++ List.replicate 31 0 ++ [522028,23968971,45558253,64790687,82875559,98532746,112237693,123230454,131505098])
def s42 : Shape := mk 6275577 ([251036216,257570536] ++ List.replicate 32 0 ++ [4266050,27303249,48593012,67333993,84873529,100336310,112968006,123724831,131505098])
def s43 : Shape := mk 6534330 ([249311715,257570536] ++ List.replicate 33 0 ++ [7859081,30596761,51395071,69590716,86935846,101325376,113721136,123983584,131505098])
def s44 : Shape := mk 8258831 ([247266490,257570536] ++ List.replicate 34 0 ++ [12877094,35123321,55376295,73377534,89649413,103803007,115704390,125708085,131505098])
def s45 : Shape := mk 10304056 ([246507055,257570536] ++ List.replicate 35 0 ++ [19448879,41149770,61208338,78136326,94172269,107831486,119474116,127753310,131505098])
def s46 : Shape := mk 11063491 ([246111969,257570536] ++ List.replicate 35 0 ++ [3786337,26234763,47741248,66726565,83418617,98960183,112360647,122278776,128512745,131505098])
def s47 : Shape := mk 11458577 ([245290148,257570536] ++ List.replicate 36 0 ++ [10967307,33221327,53654561,72403942,88601617,103884430,115560393,123433297,128907831,131505098])
def s48 : Shape := mk 12280398 ([243975510,257570536] ++ List.replicate 37 0 ++ [18775692,39956461,60153759,78408763,94347685,107905997,117536735,124650204,129729652,131505098])
def s49 : Shape := mk 13595036 ([243514702,257570536] ++ List.replicate 37 0 ++ [1662183,26825464,47770297,67473218,85469469,99683890,111196977,120068280,126786663,131044290,131505098])
def s50 : Shape := mk 14055844 ([241032521,257570536] ++ List.replicate 38 0 ++ [10172763,35100108,55550564,74994732,91266482,103435678,114189330,122665547,128562109,131505098,0])
def s51 : Shape := mk 16538025 ([239393586,257570536] ++ List.replicate 39 0 ++ [20929588,45362556,65554259,83273926,97500451,108910212,119268778,126923174,131505098,0,0])
def s52 : Shape := mk 18176960 ([237635752,257570536] ++ List.replicate 39 0 ++ [2094573,32830971,57005186,75472388,91146830,104613920,115628595,125165340,131505098,0,0,0])
def s53 : Shape := mk 19934794 ([235753403,257570536] ++ List.replicate 40 0 ++ [15753790,46231435,68681149,85103126,100018133,113090137,123282991,131505098] ++ List.replicate 4 0)
def s54 : Shape := mk 21817143 ([235097294,257570536] ++ List.replicate 41 0 ++ [31036603,59789747,80194236,95856778,110376699,122626882,131505098] ++ List.replicate 5 0)
def s55 : Shape := mk 22473252 ([233039965,257570536] ++ List.replicate 41 0 ++ [14530889,45251024,71958943,91603997,106871453,120569553,131505098] ++ List.replicate 6 0)
def s56 : Shape := mk 24530581 ([231592048,257570536] ++ List.replicate 42 0 ++ [30802639,59477549,85426033,104676001,119121636,131505098] ++ List.replicate 7 0)
def s57 : Shape := mk 25978498 ([230844513,257570536] ++ List.replicate 42 0 ++ [16789783,46477081,74392556,99945954,118374101,131505098] ++ List.replicate 8 0)
def s58 : Shape := mk 26726033 ([226862001,257570536] ++ List.replicate 42 0 ++ [1440653,33211760,62139623,89660012,114391589,131505098] ++ List.replicate 9 0)
def s59 : Shape := mk 30708545 ([220558571,257570536] ++ List.replicate 43 0 ++ [21845142,52856814,81389591,108088159,131505098] ++ List.replicate 10 0)
def s60 : Shape := mk 37011975 ([218591580,257570536] ++ List.replicate 43 0 ++ [8842064,47793626,78410212,106121168,131505098] ++ List.replicate 11 0)
def s61 : Shape := mk 38978966 ([217579192,257570536] ++ List.replicate 44 0 ++ [36757539,75314015,105108780,131505098] ++ List.replicate 12 0)
def s62 : Shape := mk 39991354 ([215495383,257570536] ++ List.replicate 44 0 ++ [23007569,65290316,103024971,131505098] ++ List.replicate 13 0)
def s63 : Shape := mk 42075163 ([207555493,257570536] ++ List.replicate 44 0 ++ [4673035,53624155,95085081,131505098] ++ List.replicate 14 0)
def s64 : Shape := mk 50015053 ([203829222,257570536] ++ List.replicate 45 0 ++ [43229511,91358810,131505098] ++ List.replicate 15 0)
def s65 : Shape := mk 53741324 ([197160849,257570536] ++ List.replicate 45 0 ++ [35156320,84690437,131505098] ++ List.replicate 16 0)
def s66 : Shape := mk 60409697 ([195756031,257570536] ++ List.replicate 45 0 ++ [30868505,83285619,131505098] ++ List.replicate 16 0)
def s67 : Shape := mk 61814515 ([192873034,257570536] ++ List.replicate 45 0 ++ [23473386,80402622,131505098] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([188360912,257570536] ++ List.replicate 45 0 ++ [12582870,75890500,131505098] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([181982518,257570536] ++ List.replicate 45 0 ++ [1138843,69512106,131505098] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([176916885,257570536] ++ List.replicate 46 0 ++ [64446473,131505098] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([171600809,257570536] ++ List.replicate 46 0 ++ [59130397,131505098] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([167913618,257570536] ++ List.replicate 46 0 ++ [55443206,131505098] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([162162025,257570536] ++ List.replicate 46 0 ++ [49691613,131505098] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([154068059,257570536] ++ List.replicate 46 0 ++ [41597647,131505098] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([149833206,257570536] ++ List.replicate 46 0 ++ [37362794,131505098] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([140974992,257570536] ++ List.replicate 46 0 ++ [28504580,131505098] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([129146943,257570536] ++ List.replicate 46 0 ++ [16676531,131505098] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([126677329,257570536] ++ List.replicate 46 0 ++ [14206917,131505098] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([113790758,257570536] ++ List.replicate 46 0 ++ [1320346,131505098] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([111103358,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([102814780,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([97096921,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([88224866,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([75829276,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([69382315,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([66095262,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([59392163,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([38223994,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([23199152,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([15403677,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,257570536] ++ List.replicate 47 0 ++ [131505098] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 65 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(257570536,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 65 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 65 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 65 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 65 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 65 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 65 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 65 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 65 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 65 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 65 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 65 base 66 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 65 base 66 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 65 base 66 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 65 base 66 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 65 base 66 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 65 base 66 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 65 base 66 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 65 base 66 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 65 base 66 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 65 base 66 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 65 base 66 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 65 base 66 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 65 base 66 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 65 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 65 base 66 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 65 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 65 base 66 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 65 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 65 base 66 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 65 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 65 base 66 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 65 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 65 base 66 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 65 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 65 base 66 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 65 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 65 base 66 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 65 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 65 base 66 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 65 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 65 base 66 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 65 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 65 base 66 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 65 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 65 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 65 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 65 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 65 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 65 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 65 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 65 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 65 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 65 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 65 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 65 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 65 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 65 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 65 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 65 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 65 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 65 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 65 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 65 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 65 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 65 base 1 dd1 xx1=true ∧ validChain [(257570536,0)] xx1=true :=
  linkRules 65 base ds1 dd2 xs1 xx2 [(257570536,0)] cc1 ss1 both2
theorem compatible_data : compatible 65 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(257570536,0)] steps=true := both1.2
end R146
