import CaseCommon
import LinkRules
namespace R148
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([315004596,315004934])
def s2 : Shape := mk 61 ([315004114,315004647,315004934])
def s3 : Shape := mk 119 ([315003067,315004223,315004705,315004934])
def s4 : Shape := mk 348 ([315000468,315003405,315004510,315004934,158345807])
def s5 : Shape := mk 543 ([314997163,315001001,315003887,315004934,140169390,158345807])
def s6 : Shape := mk 1166 ([314990520,314998319,315002106,315004934,120235762,140170013,158345807])
def s7 : Shape := mk 2947 ([314981693,314993457,315001205,315004934,98421566,120238166,140171794,158345807])
def s8 : Shape := mk 3848 ([314971296,314985531,314997244,315004934,75952162,98424871,120240848,140172695,158345807])
def s9 : Shape := mk 7809 ([314958773,314979095,314993279,315004934,51429390,75959428,98431514,120245710,140176656,158345807])
def s10 : Shape := mk 11774 ([314937670,314970537,314990808,315004934,25462666,51440621,75970036,98440341,120253636,140180621,158345807])
def s11 : Shape := mk 14245 ([314901426,314951905,314984721,315004934,0,25476368,51453700,75981334,98450738,120260072,140183092,158345807])
def s12 : Shape := mk 20332 ([314864067,314921748,314972176,315004934,0,0,25495534,51471085,75997818,98463261,120268630,140189179,158345807])
def s13 : Shape := mk 32877 ([314812981,314896934,314954564,315004934,0,0,0,25525464,51500114,76022886,98484364,120287262,140201724,158345807])
def s14 : Shape := mk 50489 ([314757588,314863460,314947362,315004934] ++ List.replicate 4 0 ++ [25572105,51542794,76061601,98520608,120317419,140219336,158345807])
def s15 : Shape := mk 57691 ([314696953,314815269,314921090,315004934] ++ List.replicate 5 0 ++ [25621987,51588711,76105047,98557967,120342233,140226538,158345807])
def s16 : Shape := mk 83963 ([314618624,314780906,314899171,315004934] ++ List.replicate 6 0 ++ [25694176,51658429,76168678,98609053,120375707,140252810,158345807])
def s17 : Shape := mk 105882 ([314526763,314724496,314886727,315004934] ++ List.replicate 7 0 ++ [25785813,51743979,76241683,98664446,120423898,140274729,158345807])
def s18 : Shape := mk 118326 ([314383663,314645079,314842761,315004934] ++ List.replicate 8 0 ++ [25883807,51829428,76309520,98725081,120458261,140287173,158345807])
def s19 : Shape := mk 162292 ([314177083,314545945,314807310,315004934] ++ List.replicate 9 0 ++ [26013222,51941231,76414121,98803410,120514671,140331139,158345807])
def s20 : Shape := mk 197743 ([313941241,314374816,314743627,315004934] ++ List.replicate 10 0 ++ [26160476,52081283,76527901,98895271,120594088,140366590,158345807])
def s21 : Shape := mk 261426 ([313733705,314202657,314636181,315004934] ++ List.replicate 11 0 ++ [26364211,52258746,76683445,99038371,120693222,140430273,158345807])
def s22 : Shape := mk 368872 ([313556412,314102567,314571468,315004934] ++ List.replicate 11 0 ++ [7050,26649120,52521736,76933991,99244951,120864351,140537719,158345807])
def s23 : Shape := mk 433585 ([313401838,313989987,314536091,315004934] ++ List.replicate 12 0 ++ [356672,26976823,52836995,77205284,99480793,121036510,140602432,158345807])
def s24 : Shape := mk 468962 ([313191436,313870790,314458888,315004934] ++ List.replicate 13 0 ++ [719752,27327459,53143665,77476503,99688329,121136600,140637809,158345807])
def s25 : Shape := mk 546165 ([312653665,313737591,314416894,315004934] ++ List.replicate 14 0 ++ [1147591,27711332,53492087,77761242,99865622,121249180,140715012,158345807])
def s26 : Shape := mk 588159 ([312014741,313241814,314325689,315004934] ++ List.replicate 15 0 ++ [1573458,28101748,53818820,77980529,100020196,121368377,140757006,158345807])
def s27 : Shape := mk 679364 ([311226291,312694095,313921117,315004934] ++ List.replicate 16 0 ++ [2055079,28519686,54129312,78226308,100230598,121501576,140848211,158345807])
def s28 : Shape := mk 1083936 ([310754806,312310217,313777970,315004934] ++ List.replicate 17 0 ++ [2877589,29234750,54779663,78841282,100768369,121997353,141252783,158345807])
def s29 : Shape := mk 1227083 ([309928204,311981879,313537239,315004934] ++ List.replicate 18 0 ++ [3735800,30028248,55537784,79522200,101407293,122545072,141395930,158345807])
def s30 : Shape := mk 1467814 ([309229828,311396008,313449632,315004934] ++ List.replicate 19 0 ++ [4770029,31027100,56459433,80401855,102195743,122928950,141636661,158345807])
def s31 : Shape := mk 1555421 ([308253694,310785239,312951368,315004934] ++ List.replicate 20 0 ++ [5856488,32036356,57426695,81277912,102667228,123257288,141724268,158345807])
def s32 : Shape := mk 2053685 ([307366080,310307369,312838863,315004934] ++ List.replicate 21 0 ++ [7364008,33501882,58801016,82247661,103493830,123843159,142222532,158345807])
def s33 : Shape := mk 2166190 ([306291452,309532260,312473498,315004934] ++ List.replicate 22 0 ++ [8942039,34988708,59883270,83186768,104192206,124453928,142335037,158345807])
def s34 : Shape := mk 2531555 ([305090736,308822997,312063754,315004934] ++ List.replicate 23 0 ++ [10794230,36436327,61187742,84250509,105168340,124931798,142700402,158345807])
def s35 : Shape := mk 2941299 ([303754428,308032025,311764235,315004934] ++ List.replicate 24 0 ++ [12651593,38150543,62661227,85636387,106055954,125706907,143110146,158345807])
def s36 : Shape := mk 3240818 ([302523233,306995236,311272782,315004934] ++ List.replicate 25 0 ++ [14665328,39923547,64346624,86823520,107130582,126416170,143409665,158345807])
def s37 : Shape := mk 3732271 ([300710240,306255494,310727446,315004934] ++ List.replicate 26 0 ++ [16929785,42100397,66025210,88389601,108331298,127207142,143901118,158345807])
def s38 : Shape := mk 4277607 ([299206647,304987837,310533040,315004934] ++ List.replicate 27 0 ++ [19651971,44324319,68136627,90135653,109667606,128243931,144446454,158345807])
def s39 : Shape := mk 4472013 ([297403083,303678650,309459789,315004934] ++ List.replicate 28 0 ++ [22070299,46630142,70077085,91666367,110898801,128983673,144640860,158345807])
def s40 : Shape := mk 5545264 ([296414017,302948337,309223853,315004934] ++ List.replicate 29 0 ++ [25449373,49643851,72681050,93970813,112711794,130251330,145714111,158345807])
def s41 : Shape := mk 5781200 ([293936386,302195207,308729476,315004934] ++ List.replicate 29 0 ++ [522028,28699018,52483752,75221432,96019742,114215387,131560517,145950047,158345807])
def s42 : Shape := mk 6275577 ([289907907,300211953,308470723,315004934] ++ List.replicate 30 0 ++ [4266050,32033296,55518511,77764738,98017712,116018951,132290830,146444424,158345807])
def s43 : Shape := mk 6534330 ([285378746,296442227,306746222,315004934] ++ List.replicate 31 0 ++ [7859081,35326808,58320570,80021461,100080029,117008017,133043960,146703177,158345807])
def s44 : Shape := mk 8258831 ([282179000,293637567,304700997,315004934] ++ List.replicate 32 0 ++ [12877094,39853368,62301794,83808279,102793596,119485648,135027214,148427678,158345807])
def s45 : Shape := mk 10304056 ([280202658,292483046,303941562,315004934] ++ List.replicate 33 0 ++ [19448879,45879817,68133837,88567071,107316452,123514127,138796940,150472903,158345807])
def s46 : Shape := mk 11063491 ([277671113,291266139,303546476,315004934] ++ List.replicate 34 0 ++ [26234763,52471295,73652064,93849362,112104366,128043288,141601600,151232338,158345807])
def s47 : Shape := mk 11458577 ([275073846,289129680,302724655,315004934] ++ List.replicate 34 0 ++ [681365,33221327,58384608,79329441,99032362,117028613,131243034,142756121,151627424,158345807])
def s48 : Shape := mk 12280398 ([270816219,287354234,301410017,315004934] ++ List.replicate 35 0 ++ [8489750,39956461,64883806,85334262,104778430,121050180,133219376,143973028,152449245,158345807])
def s49 : Shape := mk 13595036 ([266234295,284411245,300949209,315004934] ++ List.replicate 36 0 ++ [16539522,47770297,72203265,92394968,110114635,124341160,135750921,146109487,153763883,158345807])
def s50 : Shape := mk 14055844 ([260355345,280290129,298467028,315004934] ++ List.replicate 37 0 ++ [24814166,55550564,79724779,98191981,113866423,127333513,138348188,147884933,154224691,158345807])
def s51 : Shape := mk 16538025 ([255076227,276893360,296828093,315004934] ++ List.replicate 37 0 ++ [2373225,35076614,65554259,88003973,104425950,119340957,132412961,142605815,150827922,156706872,158345807])
def s52 : Shape := mk 18176960 ([250779935,273253177,295070259,315004934] ++ List.replicate 38 0 ++ [14274608,46719244,75472388,95876877,111539419,126059340,138309523,147187739,154949038,158345807,0])
def s53 : Shape := mk 19934794 ([246184148,270714719,293187910,315004934] ++ List.replicate 39 0 ++ [27675072,58395207,85103126,104748180,120015636,133713736,144649281,153066689,158345807,0,0])
def s54 : Shape := mk 21817143 ([242022793,268001281,292531801,315004934] ++ List.replicate 39 0 ++ [9500861,41233384,69908294,95856778,115106746,129552381,141935843,152410580,158345807,0,0,0])
def s55 : Shape := mk 22473252 ([237770012,264496035,290474472,315004934] ++ List.replicate 40 0 ++ [23715282,53402580,81318055,106871453,125299600,138430597,150353251,158345807] ++ List.replicate 4 0)
def s56 : Shape := mk 24530581 ([231592048,262300583,289026555,315004934] ++ List.replicate 40 0 ++ [6170700,37941807,66869670,94390059,119121636,136235145,148905334,158345807] ++ List.replicate 5 0)
def s57 : Shape := mk 25978498 ([220558571,257570536,288279020,315004934] ++ List.replicate 41 0 ++ [21845142,52856814,81389591,108088159,131505098,148157799,158345807] ++ List.replicate 6 0)
def s58 : Shape := mk 26726033 ([208305638,247284594,284296508,315004934] ++ List.replicate 42 0 ++ [37507684,68124270,95835226,121219156,144175287,158345807] ++ List.replicate 7 0)
def s59 : Shape := mk 30708545 ([199022829,239014173,277993078,315004934] ++ List.replicate 42 0 ++ [18201176,56757652,86552417,112948735,137871857,158345807] ++ List.replicate 8 0)
def s60 : Shape := mk 37011975 ([193959641,236034794,276026087,315004934] ++ List.replicate 42 0 ++ [1471827,43754574,81489229,109969356,135904866,158345807] ++ List.replicate 9 0)
def s61 : Shape := mk 38978966 ([182923554,232938597,275013699,315004934] ++ List.replicate 43 0 ++ [28992216,70453142,106873159,134892478,158345807] ++ List.replicate 10 0)
def s62 : Shape := mk 39991354 ([169173584,222914898,272929890,315004934] ++ List.replicate 43 0 ++ [8573873,56703172,96849460,132808669,158345807] ++ List.replicate 11 0)
def s63 : Shape := mk 42075163 ([150839050,211248737,264990000,315004934] ++ List.replicate 44 0 ++ [38368638,85183299,124868779,158345807] ++ List.replicate 12 0)
def s64 : Shape := mk 50015053 ([139039588,200854093,261263729,315004934] ++ List.replicate 44 0 ++ [26569176,74788655,121142508,158345807] ++ List.replicate 13 0)
def s65 : Shape := mk 53741324 ([128083400,192780902,254595356,315004934] ++ List.replicate 44 0 ++ [15612988,66715464,114474135,158345807] ++ List.replicate 14 0)
def s66 : Shape := mk 60409697 ([119283463,188493087,253190538,315004934] ++ List.replicate 44 0 ++ [6813051,62427649,113069317,158345807] ++ List.replicate 15 0)
def s67 : Shape := mk 61814515 ([105509950,181097968,250307541,315004934] ++ List.replicate 45 0 ++ [55032530,110186320,158345807] ++ List.replicate 16 0)
def s68 : Shape := mk 64697512 ([89553801,170207452,245795419,315004934] ++ List.replicate 45 0 ++ [44142014,105674198,158345807] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([72793698,158763425,239417025,315004934] ++ List.replicate 45 0 ++ [32697987,99295804,158345807] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([58724798,148381716,234351392,315004934] ++ List.replicate 45 0 ++ [22316278,94230171,158345807] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([43969938,139378449,229035316,315004934] ++ List.replicate 45 0 ++ [13313011,88914095,158345807] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([26437188,129939665,225348125,315004934] ++ List.replicate 45 0 ++ [3874227,85226904,158345807] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([8356776,116094106,219596532,315004934] ++ List.replicate 46 0 ++ [79475311,158345807] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,103765287,211502566,315004934] ++ List.replicate 46 0 ++ [71381345,158345807] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,90672220,207267713,315004934] ++ List.replicate 46 0 ++ [67146492,158345807] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,69985957,198409499,315004934] ++ List.replicate 46 0 ++ [58288278,158345807] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,55688294,186581450,315004934] ++ List.replicate 46 0 ++ [46460229,158345807] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,40332109,184111836,315004934] ++ List.replicate 46 0 ++ [43990615,158345807] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,24758138,171225265,315004934] ++ List.replicate 46 0 ++ [31104044,158345807] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,13782160,168537865,315004934] ++ List.replicate 46 0 ++ [28416644,158345807] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,160249287,315004934] ++ List.replicate 46 0 ++ [20128066,158345807] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,154531428,315004934] ++ List.replicate 46 0 ++ [14410207,158345807] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,145659373,315004934] ++ List.replicate 46 0 ++ [5538152,158345807] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,133263783,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,126816822,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,123529769,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,0,116826670,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,0,95658501,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,0,80633659,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,0,72838184,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,0,56665478,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,0,48281911,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,0,35326034,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,8004151,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,3262912,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 ([0,0,0,315004934] ++ List.replicate 47 0 ++ [158345807] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 67 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(315004934,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 67 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 67 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 67 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 67 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 67 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 67 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 67 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 67 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 67 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 67 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 67 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 67 base 68 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 67 base 68 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 67 base 68 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 67 base 68 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 67 base 68 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 67 base 68 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 67 base 68 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 67 base 68 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 67 base 68 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 67 base 68 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 67 base 68 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 67 base 68 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 67 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 67 base 68 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 67 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 67 base 68 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 67 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 67 base 68 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 67 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 67 base 68 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 67 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 67 base 68 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 67 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 67 base 68 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 67 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 67 base 68 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 67 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 67 base 68 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 67 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 67 base 68 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 67 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 67 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 67 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 67 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 67 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 67 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 67 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 67 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 67 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 67 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 67 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 67 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 67 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 67 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 67 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 67 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 67 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 67 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 67 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 67 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 67 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 67 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 67 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 67 base 1 dd1 xx1=true ∧ validChain [(315004934,0)] xx1=true :=
  linkRules 67 base ds1 dd2 xs1 xx2 [(315004934,0)] cc1 ss1 both2
theorem compatible_data : compatible 67 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(315004934,0)] steps=true := both1.2
end R148
