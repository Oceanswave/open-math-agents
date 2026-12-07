import CaseCommon
import LinkRules
namespace R151
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([430982235,430985172])
def s2 : Shape := mk 61 ([430978448,430982286,430985172])
def s3 : Shape := mk 119 ([430970758,430978557,430982344,430985172])
def s4 : Shape := mk 348 ([430959332,430971096,430978844,430982573,430985172])
def s5 : Shape := mk 543 ([430945630,430959865,430971578,430979268,430982768,430985172])
def s6 : Shape := mk 1166 ([430926464,430946786,430960970,430972625,430980086,430983391,430985172])
def s7 : Shape := mk 2947 ([430896534,430929401,430949672,430963798,430975224,430982490,430985172,214399205])
def s8 : Shape := mk 3848 ([430849893,430900372,430933188,430953401,430967298,430978529,430985172,191929801,214399205])
def s9 : Shape := mk 7809 ([430800011,430857692,430908120,430940878,430960862,430974564,430985172,167407029,191933762,214399205])
def s10 : Shape := mk 11774 ([430727822,430811775,430869405,430919775,430952304,430972093,430985172,141440305,167414955,191937727,214399205])
def s11 : Shape := mk 14245 ([430636185,430742057,430825959,430883531,430933672,430966006,430985172,114728517,141450702,167421391,191940198,214399205])
def s12 : Shape := mk 20332 ([430538191,430656507,430762328,430846172,430903515,430953461,430985172,84040304,114745001,141463225,167429949,191946285,214399205])
def s13 : Shape := mk 32877 ([430408776,430571058,430689323,430795086,430878701,430935849,430985172,47061206,84069333,114770069,141484328,167448581,191958830,214399205])
def s14 : Shape := mk 50489 ([430261522,430459255,430621486,430739693,430845227,430928647,430985172,8132729,47107847,84112013,114808784,141520572,167478738,191976442,214399205])
def s15 : Shape := mk 57691 ([430057787,430319203,430516885,430679058,430797036,430902375,430985172,0,8186572,47157729,84157930,114852230,141557931,167503552,191983644,214399205])
def s16 : Shape := mk 83963 ([429772878,430141740,430403105,430600729,430762673,430880456,430985172,0,0,8262726,47229918,84227648,114915861,141609017,167537026,192009916,214399205])
def s17 : Shape := mk 105882 ([429445175,429878750,430247561,430508868,430706263,430868012,430985172,0,0,0,8356834,47321555,84313198,114988866,141664410,167585217,192031835,214399205])
def s18 : Shape := mk 118326 ([429094539,429563491,429997015,430365768,430626846,430824046,430985172] ++ List.replicate 4 0 ++ [8460915,47419549,84398647,115056703,141725045,167619580,192044279,214399205])
def s19 : Shape := mk 162292 ([428710666,429256821,429725722,430159188,430527712,430788595,430985172] ++ List.replicate 5 0 ++ [8602875,47548964,84510450,115161304,141803374,167675990,192088245,214399205])
def s20 : Shape := mk 197743 ([428320250,428908399,429454503,429923346,430356583,430724912,430985172] ++ List.replicate 6 0 ++ [8767741,47696218,84650502,115275084,141895235,167755407,192123696,214399205])
def s21 : Shape := mk 261426 ([427902312,428581666,429169764,429715810,430184424,430617466,430985172] ++ List.replicate 7 0 ++ [8978678,47899953,84827965,115430628,142038335,167854541,192187379,214399205])
def s22 : Shape := mk 368872 ([427187248,428271174,428950477,429538517,430084334,430552753,430985172] ++ List.replicate 8 0 ++ [9289859,48184862,85090955,115681174,142244915,168025670,192294825,214399205])
def s23 : Shape := mk 433585 ([426393750,427620823,428704698,429383943,429971754,430517376,430985172] ++ List.replicate 9 0 ++ [9639481,48512565,85406214,115952467,142480757,168197829,192359538,214399205])
def s24 : Shape := mk 468962 ([425394898,426862702,428089724,429173541,429852557,430440173,430985172] ++ List.replicate 10 0 ++ [10002561,48863201,85712884,116223686,142688293,168297919,192394915,214399205])
def s25 : Shape := mk 546165 ([424385642,425941053,427408806,428635770,429719358,430398179,430985172] ++ List.replicate 11 0 ++ [10430400,49247074,86061306,116508425,142865586,168410499,192472118,214399205])
def s26 : Shape := mk 588159 ([422920116,424973791,426529151,427996846,429223581,430306974,430985172] ++ List.replicate 12 0 ++ [10856267,49637490,86388039,116727712,143020160,168529696,192514112,214399205])
def s27 : Shape := mk 679364 ([421433290,423599470,425653094,427208396,428675862,429902402,430985172] ++ List.replicate 13 0 ++ [11337888,50055428,86698531,116973491,143230562,168662895,192605317,214399205])
def s28 : Shape := mk 1083936 ([419985671,422517216,424683345,426736911,428291984,429759255,430985172] ++ List.replicate 14 0 ++ [12160398,50770492,87348882,117588465,143768333,169158672,193009889,214399205])
def s29 : Shape := mk 1227083 ([418271455,421212744,423744238,425910309,427963646,429518524,430985172] ++ List.replicate 15 0 ++ [13018609,51563990,88107003,118269383,144407257,169706391,193153036,214399205])
def s30 : Shape := mk 1467814 ([416498451,419739259,422680497,425211933,427377775,429430917,430985172] ++ List.replicate 16 0 ++ [14052838,52562842,89028652,119149038,145195707,170090269,193393767,214399205])
def s31 : Shape := mk 1555421 ([414321601,418053862,421294619,424235799,426767006,428932653,430985172] ++ List.replicate 17 0 ++ [15139297,53572098,89995914,120025095,145667192,170418607,193481374,214399205])
def s32 : Shape := mk 2053685 ([412097679,416375276,420107486,423348185,426289136,428820148,430985172] ++ List.replicate 18 0 ++ [16646817,55037624,91370235,120994844,146493794,171004478,193979638,214399205])
def s33 : Shape := mk 2166190 ([409791856,414263859,418541405,422273557,425514027,428454783,430985172] ++ List.replicate 19 0 ++ [18224848,56524450,92452489,121933951,147192170,171615247,194092143,214399205])
def s34 : Shape := mk 2531555 ([406778147,412323401,416795353,421072841,424804764,428045039,430985172] ++ List.replicate 20 0 ++ [20077039,57972069,93756961,122997692,148168304,172093117,194457508,214399205])
def s35 : Shape := mk 2941299 ([403938246,409719436,415264639,419736533,424013792,427745520,430985172] ++ List.replicate 21 0 ++ [21934402,59686285,95230446,124383570,149055918,172868226,194867252,214399205])
def s36 : Shape := mk 3240818 ([400903487,407179054,412960193,418505338,422977003,427254067,430985172] ++ List.replicate 22 0 ++ [23948137,61459289,96915843,125570703,150130546,173577489,195166771,214399205])
def s37 : Shape := mk 3732271 ([398101428,404635748,410911264,416692345,422237261,426708731,430985172] ++ List.replicate 23 0 ++ [26212594,63636139,98594429,127136784,151331262,174368461,195658224,214399205])
def s38 : Shape := mk 4277607 ([394120204,402379025,408913294,415188752,420969604,426514325,430985172] ++ List.replicate 24 0 ++ [28934780,65860061,100705846,128882836,152667570,175405250,196203560,214399205])
def s39 : Shape := mk 4472013 ([388288161,398592207,406850977,413385188,419660417,425441074,430985172] ++ List.replicate 25 0 ++ [31353108,68165884,102646304,130413550,153898765,176144992,196397966,214399205])
def s40 : Shape := mk 5545264 ([382769934,393833415,404137410,412396122,418930104,425205138,430985172] ++ List.replicate 26 0 ++ [34732182,71179593,105250269,132717996,155711758,177412649,197471217,214399205])
def s41 : Shape := mk 5781200 ([377092557,388551124,399614554,409918491,418176974,424710761,430985172] ++ List.replicate 26 0 ++ [522028,37981827,74019494,107790651,134766925,157215351,178721836,197707153,214399205])
def s42 : Shape := mk 6275577 ([371087736,383368124,394826640,405890012,416193720,424452008,430985172] ++ List.replicate 27 0 ++ [4266050,41316105,77054253,110333957,136764895,159018915,179452149,198201530,214399205])
def s43 : Shape := mk 6534330 ([364027030,377622056,389902393,401360851,412423994,422727507,430985172] ++ List.replicate 28 0 ++ [7859081,44609617,79856312,112590680,138827212,160007981,180205279,198460283,214399205])
def s44 : Shape := mk 8258831 ([358230017,372285851,385880826,398161105,409619334,420682282,430985172] ++ List.replicate 29 0 ++ [12877094,49136177,83837536,116377498,141540779,162485612,182188533,200184784,214399205])
def s45 : Shape := mk 10304056 ([351996048,368534063,382589846,396184763,408464813,419922847,430985172] ++ List.replicate 30 0 ++ [19448879,55162626,89669579,121136290,146063635,166514091,185958259,202230009,214399205])
def s46 : Shape := mk 11063491 ([344882579,363059529,379597493,393653218,407247906,419527761,430985172] ++ List.replicate 31 0 ++ [26234763,61754104,95187806,126418581,150851549,171043252,188762919,202989444,214399205])
def s47 : Shape := mk 11458577 ([336406362,356341146,374518045,391055951,405111447,418705940,430985172] ++ List.replicate 32 0 ++ [33221327,67667417,100865183,131601581,155775796,174242998,189917440,203384530,214399205])
def s48 : Shape := mk 12280398 ([326869617,348686750,368621483,386798324,403336001,417391302,430985172] ++ List.replicate 32 0 ++ [3426562,39956461,74166615,106870004,137347649,159797363,176219340,191134347,204206351,214399205])
def s49 : Shape := mk 13595036 ([317991401,340464643,362281725,382216400,400393012,416930494,430985172] ++ List.replicate 33 0 ++ [11476334,47770297,81486074,113930710,142683854,163088343,178750885,193270806,205520989,214399205])
def s50 : Shape := mk 14055844 ([307516664,332047235,354520426,376337450,396271896,414448313,430985172] ++ List.replicate 34 0 ++ [19750978,55550564,89007588,119727723,146435642,166080696,181348152,195046252,205981797,214399205])
def s51 : Shape := mk 16538025 ([298076191,324054679,348585199,371058332,392875127,412809378,430985172] ++ List.replicate 35 0 ++ [30013426,65554259,97286782,125961692,151910176,171160144,185605779,197989241,208463978,214399205])
def s52 : Shape := mk 18176960 ([289527118,316253141,342231578,366762040,389234944,411051544,430985172] ++ List.replicate 36 0 ++ [41656056,75472388,105159686,133075161,158628559,177056706,190187703,202110357,210102913,214399205])
def s53 : Shape := mk 19934794 ([278753367,309461902,336187874,362166253,386696486,409169195,430985172] ++ List.replicate 36 0 ++ [11575797,53332019,85103126,114030989,141551378,166282955,183396464,196066653,205507126,211860747,214399205])
def s54 : Shape := mk 21817143 ([263558535,300570500,331278984,358004898,383983048,408513086,430985172] ++ List.replicate 37 0 ++ [25134109,64845106,95856778,124389555,151088123,174505062,191157763,201345771,209147309,213743096,214399205])
def s55 : Shape := mk 22473252 ([247052821,286031777,323043691,353752117,380477802,406455757,430985172] ++ List.replicate 38 0 ++ [37303305,76254867,106871453,134582409,159966339,182922470,197092990,205642063,211685767,214399205,0])
def s56 : Shape := mk 24530581 ([231592048,271583392,310562297,347574153,378282350,405007840,430985172] ++ List.replicate 38 0 ++ [8092562,50770395,89326871,119121636,145517954,170441076,190915026,203446611,210237850,214399205,0,0])
def s57 : Shape := mk 25978498 ([215495383,257570536,297561829,336540676,373552303,404260305,430985172] ++ List.replicate 39 0 ++ [23007569,65290316,103024971,131505098,157440608,179881549,198716564,209490315,214399205,0,0,0])
def s58 : Shape := mk 26726033 ([192206363,242221406,284296508,324287743,363266361,400277793,430985172] ++ List.replicate 40 0 ++ [38275025,79735951,116155968,144175287,167628616,188430622,205507803,214399205] ++ List.replicate 4 0)
def s59 : Shape := mk 30708545 ([169173584,222914898,272929890,315004934,354995940,393974363,430985172] ++ List.replicate 40 0 ++ [8573873,56703172,96849460,132808669,158345807,180160201,199204373,214399205] ++ List.replicate 5 0)
def s60 : Shape := mk 37011975 ([145775862,206185549,259926812,309941746,352016561,392007372,430985172] ++ List.replicate 41 0 ++ [33305450,80120111,119805591,153282619,177180822,197237382,214399205] ++ List.replicate 6 0)
def s61 : Shape := mk 38978966 ([122940313,184754818,245164454,298905659,348920364,390994984,430985172] ++ List.replicate 41 0 ++ [10469901,58689380,105043233,142246532,174084625,196224994,214399205] ++ List.replicate 7 0)
def s62 : Shape := mk 39991354 ([98234155,162931657,224746111,285155689,338896665,388911175,430985172] ++ List.replicate 42 0 ++ [36866219,84624890,128496562,164060926,194141185,214399205] ++ List.replicate 8 0)
def s63 : Shape := mk 42075163 ([71099684,140309308,205006759,266821155,327230504,380971285,430985172] ++ List.replicate 42 0 ++ [14243870,64885538,110162028,152394765,186201295,214399205] ++ List.replicate 9 0)
def s64 : Shape := mk 50015053 ([45526709,121114727,190324300,255021693,316835860,377245014,430985172] ++ List.replicate 43 0 ++ [50203079,98362566,142000121,182475024,214399205] ++ List.replicate 10 0)
def s65 : Shape := mk 53741324 ([18614372,99268023,174855990,244065505,308762669,370576641,430985172] ++ List.replicate 43 0 ++ [34734769,87406378,133926930,175806651,214399205] ++ List.replicate 11 0)
def s66 : Shape := mk 60409697 ([0,79024059,159677659,235265568,304474854,369171823,430985172] ++ List.replicate 43 0 ++ [19556438,78606441,129639115,174401833,214399205] ++ List.replicate 12 0)
def s67 : Shape := mk 61814515 ([0,54868837,140838513,221492055,297079735,366288826,430985172] ++ List.replicate 43 0 ++ [717292,64832928,122243996,171518836,214399205] ++ List.replicate 13 0)
def s68 : Shape := mk 64697512 ([0,29909421,119566288,205535906,286189219,361776704,430985172] ++ List.replicate 44 0 ++ [48876779,111353480,167006714,214399205] ++ List.replicate 14 0)
def s69 : Shape := mk 69209634 ([0,3710534,99118994,188775803,274745192,355398310,430985172] ++ List.replicate 44 0 ++ [32116676,99909453,160628320,214399205] ++ List.replicate 15 0)
def s70 : Shape := mk 75588028 ([0,0,79298501,174706903,264363483,350332677,430985172] ++ List.replicate 44 0 ++ [18047776,89527744,155562687,214399205] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([0,0,56449675,159952043,255360216,345016601,430985172] ++ List.replicate 44 0 ++ [3292916,80524477,150246611,214399205] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([0,0,34682072,142419293,245921432,341329410,430985172] ++ List.replicate 45 0 ++ [71085693,146559420,214399205] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([0,0,7743446,124338881,232075873,335577817,430985172] ++ List.replicate 45 0 ++ [57240134,140807827,214399205] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,0,0,103151848,219747054,327483851,430985172] ++ List.replicate 45 0 ++ [44911315,132713861,214399205] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,0,0,78230732,206653987,323248998,430985172] ++ List.replicate 45 0 ++ [31818248,128479008,214399205] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,0,0,55074855,185967724,314390784,430985172] ++ List.replicate 45 0 ++ [11131985,119620794,214399205] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,0,0,27890621,171670061,302562735,430985172] ++ List.replicate 46 0 ++ [107792745,214399205] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,0,0,9847036,156313876,300093121,430985172] ++ List.replicate 46 0 ++ [105323131,214399205] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 (List.replicate 4 0 ++ [140739905,287206550,430985172] ++ List.replicate 46 0 ++ [92436560,214399205] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 (List.replicate 4 0 ++ [129763927,284519150,430985172] ++ List.replicate 46 0 ++ [89749160,214399205] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 (List.replicate 4 0 ++ [115757490,276230572,430985172] ++ List.replicate 46 0 ++ [81460582,214399205] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 (List.replicate 4 0 ++ [101167576,270512713,430985172] ++ List.replicate 46 0 ++ [75742723,214399205] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 (List.replicate 4 0 ++ [79899931,261640658,430985172] ++ List.replicate 46 0 ++ [66870668,214399205] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 (List.replicate 4 0 ++ [61057380,249245068,430985172] ++ List.replicate 46 0 ++ [54475078,214399205] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 (List.replicate 4 0 ++ [51323366,242798107,430985172] ++ List.replicate 46 0 ++ [48028117,214399205] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 (List.replicate 4 0 ++ [41333214,239511054,430985172] ++ List.replicate 46 0 ++ [44741064,214399205] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 (List.replicate 4 0 ++ [13461946,232807955,430985172] ++ List.replicate 46 0 ++ [38037965,214399205] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 (List.replicate 5 0 ++ [211639786,430985172] ++ List.replicate 46 0 ++ [16869796,214399205] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 (List.replicate 5 0 ++ [196614944,430985172] ++ List.replicate 46 0 ++ [1844954,214399205] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 (List.replicate 5 0 ++ [188819469,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 (List.replicate 5 0 ++ [172646763,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 (List.replicate 5 0 ++ [164263196,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 (List.replicate 5 0 ++ [151307319,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 (List.replicate 5 0 ++ [123985436,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 (List.replicate 5 0 ++ [119244197,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 5 0 ++ [74060639,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 5 0 ++ [57961231,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 5 0 ++ [29926163,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 5 0 ++ [12364059,430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 6 0 ++ [430985172] ++ List.replicate 47 0 ++ [214399205] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 70 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(430985172,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 70 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 70 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 70 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 70 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 70 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 70 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 70 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 70 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 70 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 70 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 70 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 70 base 71 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 70 base 71 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 70 base 71 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 70 base 71 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 70 base 71 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 70 base 71 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 70 base 71 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 70 base 71 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 70 base 71 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 70 base 71 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 70 base 71 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 70 base 71 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 70 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 70 base 71 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 70 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 70 base 71 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 70 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 70 base 71 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 70 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 70 base 71 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 70 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 70 base 71 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 70 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 70 base 71 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 70 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 70 base 71 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 70 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 70 base 71 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 70 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 70 base 71 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 70 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 70 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 70 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 70 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 70 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 70 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 70 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 70 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 70 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 70 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 70 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 70 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 70 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 70 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 70 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 70 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 70 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 70 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 70 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 70 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 70 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 70 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 70 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 70 base 1 dd1 xx1=true ∧ validChain [(430985172,0)] xx1=true :=
  linkRules 70 base ds1 dd2 xs1 xx2 [(430985172,0)] cc1 ss1 both2
theorem compatible_data : compatible 70 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(430985172,0)] steps=true := both1.2
end R151
