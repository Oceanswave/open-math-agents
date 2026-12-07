import CaseCommon
import LinkRules
namespace R149
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([352016028,352016561])
def s2 : Shape := mk 61 ([352014923,352016079,352016561])
def s3 : Shape := mk 119 ([352012095,352015032,352016137,352016561])
def s4 : Shape := mk 348 ([352008595,352012433,352015319,352016366,352016561])
def s5 : Shape := mk 543 ([352001329,352009128,352012915,352015743,352016561,177180822])
def s6 : Shape := mk 1166 ([351990721,352002485,352010233,352013962,352016561,157247194,177180822])
def s7 : Shape := mk 2947 ([351979423,351993658,352005371,352013061,352016561,135432998,157248975,177180822])
def s8 : Shape := mk 3848 ([351962939,351983261,351997445,352009100,352016561,112963594,135435680,157249876,177180822])
def s9 : Shape := mk 7809 ([351937871,351970738,351991009,352005135,352016561,88440822,112970237,135440542,157253837,177180822])
def s10 : Shape := mk 11774 ([351899156,351949635,351982451,352002664,352016561,62474098,88451430,112979064,135448468,157257802,177180822])
def s11 : Shape := mk 14245 ([351855710,351913391,351963819,351996577,352016561,35762310,62487177,88462728,112989461,135454904,157260273,177180822])
def s12 : Shape := mk 20332 ([351792079,351876032,351933662,351984032,352016561,5074097,35781476,62504562,88479212,113001984,135463462,157266360,177180822])
def s13 : Shape := mk 32877 ([351719074,351824946,351908848,351966420,352016561,0,5105808,35811406,62533591,88504280,113023087,135482094,157278905,177180822])
def s14 : Shape := mk 50489 ([351651237,351769553,351875374,351959218,352016561,0,0,5153350,35858047,62576271,88542995,113059331,135512251,157296517,177180822])
def s15 : Shape := mk 57691 ([351546636,351708918,351827183,351932946,352016561,0,0,0,5207193,35907929,62622188,88586441,113096690,135537065,157303719,177180822])
def s16 : Shape := mk 83963 ([351432856,351630589,351792820,351911027,352016561] ++ List.replicate 4 0 ++ [5283347,35980118,62691906,88650072,113147776,135570539,157329991,177180822])
def s17 : Shape := mk 105882 ([351277312,351538728,351736410,351898583,352016561] ++ List.replicate 5 0 ++ [5377455,36071755,62777456,88723077,113203169,135618730,157351910,177180822])
def s18 : Shape := mk 118326 ([351026766,351395628,351656993,351854617,352016561] ++ List.replicate 6 0 ++ [5481536,36169749,62862905,88790914,113263804,135653093,157364354,177180822])
def s19 : Shape := mk 162292 ([350755473,351189048,351557859,351819166,352016561] ++ List.replicate 7 0 ++ [5623496,36299164,62974708,88895515,113342133,135709503,157408320,177180822])
def s20 : Shape := mk 197743 ([350484254,350953206,351386730,351755483,352016561] ++ List.replicate 8 0 ++ [5788362,36446418,63114760,89009295,113433994,135788920,157443771,177180822])
def s21 : Shape := mk 261426 ([350199515,350745670,351214571,351648037,352016561] ++ List.replicate 9 0 ++ [5999299,36650153,63292223,89164839,113577094,135888054,157507454,177180822])
def s22 : Shape := mk 368872 ([349980228,350568377,351114481,351583324,352016561] ++ List.replicate 10 0 ++ [6310480,36935062,63555213,89415385,113783674,136059183,157614900,177180822])
def s23 : Shape := mk 433585 ([349734449,350413803,351001901,351547947,352016561] ++ List.replicate 11 0 ++ [6660102,37262765,63870472,89686678,114019516,136231342,157679613,177180822])
def s24 : Shape := mk 468962 ([349119475,350203401,350882704,351470744,352016561] ++ List.replicate 12 0 ++ [7023182,37613401,64177142,89957897,114227052,136331432,157714990,177180822])
def s25 : Shape := mk 546165 ([348438557,349665630,350749505,351428750,352016561] ++ List.replicate 13 0 ++ [7451021,37997274,64525564,90242636,114404345,136444012,157792193,177180822])
def s26 : Shape := mk 588159 ([347558902,349026706,350253728,351337545,352016561] ++ List.replicate 14 0 ++ [7876888,38387690,64852297,90461923,114558919,136563209,157834187,177180822])
def s27 : Shape := mk 679364 ([346682845,348238256,349706009,350932973,352016561] ++ List.replicate 15 0 ++ [8358509,38805628,65162789,90707702,114769321,136696408,157925392,177180822])
def s28 : Shape := mk 1083936 ([345713096,347766771,349322131,350789826,352016561] ++ List.replicate 16 0 ++ [9181019,39520692,65813140,91322676,115307092,137192185,158329964,177180822])
def s29 : Shape := mk 1227083 ([344773989,346940169,348993793,350549095,352016561] ++ List.replicate 17 0 ++ [10039230,40314190,66571261,92003594,115946016,137739904,158473111,177180822])
def s30 : Shape := mk 1467814 ([343710248,346241793,348407922,350461488,352016561] ++ List.replicate 18 0 ++ [11073459,41313042,67492910,92883249,116734466,138123782,158713842,177180822])
def s31 : Shape := mk 1555421 ([342324370,345265659,347797153,349963224,352016561] ++ List.replicate 19 0 ++ [12159918,42322298,68460172,93759306,117205951,138452120,158801449,177180822])
def s32 : Shape := mk 2053685 ([341137237,344378045,347319283,349850719,352016561] ++ List.replicate 20 0 ++ [13667438,43787824,69834493,94729055,118032553,139037991,159299713,177180822])
def s33 : Shape := mk 2166190 ([339571156,343303417,346544174,349485354,352016561] ++ List.replicate 21 0 ++ [15245469,45274650,70916747,95668162,118730929,139648760,159412218,177180822])
def s34 : Shape := mk 2531555 ([337825104,342102701,345834911,349075610,352016561] ++ List.replicate 22 0 ++ [17097660,46722269,72221219,96731903,119707063,140126630,159777583,177180822])
def s35 : Shape := mk 2941299 ([336294390,340766393,345043939,348776091,352016561] ++ List.replicate 23 0 ++ [18955023,48436485,73694704,98117781,120594677,140901739,160187327,177180822])
def s36 : Shape := mk 3240818 ([333989944,339535198,344007150,348284638,352016561] ++ List.replicate 24 0 ++ [20968758,50209489,75380101,99304914,121669305,141611002,160486846,177180822])
def s37 : Shape := mk 3732271 ([331941015,337722205,343267408,347739302,352016561] ++ List.replicate 25 0 ++ [23233215,52386339,77058687,100870995,122870021,142401974,160978299,177180822])
def s38 : Shape := mk 4277607 ([329943045,336218612,341999751,347544896,352016561] ++ List.replicate 26 0 ++ [25955401,54610261,79170104,102617047,124206329,143438763,161523635,177180822])
def s39 : Shape := mk 4472013 ([327880728,334415048,340690564,346471645,352016561] ++ List.replicate 27 0 ++ [28373729,56916084,81110562,104147761,125437524,144178505,161718041,177180822])
def s40 : Shape := mk 5545264 ([325167161,333425982,339960251,346235709,352016561] ++ List.replicate 28 0 ++ [31752803,59929793,83714527,106452207,127250517,145446162,162791292,177180822])
def s41 : Shape := mk 5781200 ([320644305,330948351,339207121,345741332,352016561] ++ List.replicate 28 0 ++ [522028,35002448,62769694,86254909,108501136,128754110,146755349,163027228,177180822])
def s42 : Shape := mk 6275577 ([315856391,326919872,337223867,345482579,352016561] ++ List.replicate 29 0 ++ [4266050,38336726,65804453,88798215,110499106,130557674,147485662,163521605,177180822])
def s43 : Shape := mk 6534330 ([310932144,322390711,333454141,343758078,352016561] ++ List.replicate 30 0 ++ [7859081,41630238,68606512,91054938,112561423,131546740,148238792,163780358,177180822])
def s44 : Shape := mk 8258831 ([306910577,319190965,330649481,341712853,352016561] ++ List.replicate 31 0 ++ [12877094,46156798,72587736,94841756,115274990,134024371,150222046,165504859,177180822])
def s45 : Shape := mk 10304056 ([303619597,317214623,329494960,340953418,352016561] ++ List.replicate 32 0 ++ [19448879,52183247,78419779,99600548,119797846,138052850,153991772,167550084,177180822])
def s46 : Shape := mk 11063491 ([300627244,314683078,328278053,340558332,352016561] ++ List.replicate 33 0 ++ [26234763,58774725,83938006,104882839,124585760,142582011,156796432,168309519,177180822])
def s47 : Shape := mk 11458577 ([295547796,312085811,326141594,339736511,352016561] ++ List.replicate 34 0 ++ [33221327,64688038,89615383,110065839,129510007,145781757,157950953,168704605,177180822])
def s48 : Shape := mk 12280398 ([289651234,307828184,324366148,338421873,352016561] ++ List.replicate 34 0 ++ [6522759,39956461,71187236,95620204,115811907,133531574,147758099,159167860,169526426,177180822])
def s49 : Shape := mk 13595036 ([283311476,303246260,321423159,337961065,352016561] ++ List.replicate 35 0 ++ [14572531,47770297,78506695,102680910,121148112,136822554,150289644,161304319,170841064,177180822])
def s50 : Shape := mk 14055844 ([275550177,297367310,317302043,335478884,352016561] ++ List.replicate 36 0 ++ [22847175,55550564,86028209,108477923,124899900,139814907,152886911,163079765,171301872,177180822])
def s51 : Shape := mk 16538025 ([269614950,292088192,313905274,333839949,352016561] ++ List.replicate 37 0 ++ [33109623,65554259,94307403,114711892,130374434,144894355,157144538,166022754,173784053,177180822])
def s52 : Shape := mk 18176960 ([263261329,287791900,310265091,332082115,352016561] ++ List.replicate 37 0 ++ [11295229,44752253,75472388,102180307,121825361,137092817,150790917,161726462,170143870,175422988,177180822])
def s53 : Shape := mk 19934794 ([257217625,283196113,307726633,330199766,352016561] ++ List.replicate 38 0 ++ [24695693,56428216,85103126,111051610,130301578,144747213,157130675,167605412,173540639,177180822,0])
def s54 : Shape := mk 21817143 ([252308735,279034758,305013195,329543657,352016561] ++ List.replicate 38 0 ++ [4437673,38254005,67941303,95856778,121410176,139838323,152969320,164891974,172884530,177180822,0,0])
def s55 : Shape := mk 22473252 ([244073442,274781977,301507949,327486328,352016561] ++ List.replicate 39 0 ++ [18652094,50423201,79351064,106871453,131603030,148716539,161386728,170827201,177180822,0,0,0])
def s56 : Shape := mk 24530581 ([231592048,268604013,299312497,326038411,352016561] ++ List.replicate 40 0 ++ [32878619,63890291,92423068,119121636,142538575,159191276,169379284,177180822] ++ List.replicate 4 0)
def s57 : Shape := mk 25978498 ([218591580,257570536,294582450,325290876,352016561] ++ List.replicate 40 0 ++ [8842064,47793626,78410212,106121168,131505098,154461229,168631749,177180822] ++ List.replicate 5 0)
def s58 : Shape := mk 26726033 ([205326259,245317603,284296508,321308364,352016561] ++ List.replicate 41 0 ++ [24504606,63061082,92855847,119252165,144175287,164649237,177180822] ++ List.replicate 6 0)
def s59 : Shape := mk 30708545 ([193959641,236034794,276026087,315004934,352016561] ++ List.replicate 41 0 ++ [1471827,43754574,81489229,109969356,135904866,158345807,177180822] ++ List.replicate 7 0)
def s60 : Shape := mk 37011975 ([180956563,230971606,273046708,313037943,352016561] ++ List.replicate 42 0 ++ [27025225,68486151,104906168,132925487,156378816,177180822] ++ List.replicate 8 0)
def s61 : Shape := mk 38978966 ([166194205,219935519,269950511,312025555,352016561] ++ List.replicate 42 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822] ++ List.replicate 9 0)
def s62 : Shape := mk 39991354 ([145775862,206185549,259926812,309941746,352016561] ++ List.replicate 43 0 ++ [33305450,80120111,119805591,153282619,177180822] ++ List.replicate 10 0)
def s63 : Shape := mk 42075163 ([126036510,187851015,248260651,302001856,352016561] ++ List.replicate 43 0 ++ [13566098,61785577,108139430,145342729,177180822] ++ List.replicate 11 0)
def s64 : Shape := mk 50015053 ([111354051,176051553,237866007,298275585,352016561] ++ List.replicate 44 0 ++ [49986115,97744786,141616458,177180822] ++ List.replicate 12 0)
def s65 : Shape := mk 53741324 ([95885741,165095365,229792816,291607212,352016561] ++ List.replicate 44 0 ++ [39029927,89671595,134948085,177180822] ++ List.replicate 13 0)
def s66 : Shape := mk 60409697 ([80707410,156295428,225505001,290202394,352016561] ++ List.replicate 44 0 ++ [30229990,85383780,133543267,177180822] ++ List.replicate 14 0)
def s67 : Shape := mk 61814515 ([61868264,142521915,218109882,287319397,352016561] ++ List.replicate 44 0 ++ [16456477,77988661,130660270,177180822] ++ List.replicate 15 0)
def s68 : Shape := mk 64697512 ([40596039,126565766,207219366,282807275,352016561] ++ List.replicate 44 0 ++ [500328,67098145,126148148,177180822] ++ List.replicate 16 0)
def s69 : Shape := mk 69209634 ([20148745,109805663,195775339,276428881,352016561] ++ List.replicate 45 0 ++ [55654118,119769754,177180822] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([328252,95736763,185393630,271363248,352016561] ++ List.replicate 45 0 ++ [45272409,114704121,177180822] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([0,80981903,176390363,266047172,352016561] ++ List.replicate 45 0 ++ [36269142,109388045,177180822] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([0,63449153,166951579,262359981,352016561] ++ List.replicate 45 0 ++ [26830358,105700854,177180822] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([0,45368741,153106020,256608388,352016561] ++ List.replicate 45 0 ++ [12984799,99949261,177180822] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,24181708,140777201,248514422,352016561] ++ List.replicate 45 0 ++ [655980,91855295,177180822] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,0,127684134,244279569,352016561] ++ List.replicate 46 0 ++ [87620442,177180822] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,0,106997871,235421355,352016561] ++ List.replicate 46 0 ++ [78762228,177180822] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,0,92700208,223593306,352016561] ++ List.replicate 46 0 ++ [66934179,177180822] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,0,77344023,221123692,352016561] ++ List.replicate 46 0 ++ [64464565,177180822] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,0,61770052,208237121,352016561] ++ List.replicate 46 0 ++ [51577994,177180822] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,0,50794074,205549721,352016561] ++ List.replicate 46 0 ++ [48890594,177180822] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,36787637,197261143,352016561] ++ List.replicate 46 0 ++ [40602016,177180822] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,22197723,191543284,352016561] ++ List.replicate 46 0 ++ [34884157,177180822] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,930078,182671229,352016561] ++ List.replicate 46 0 ++ [26012102,177180822] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,0,170275639,352016561] ++ List.replicate 46 0 ++ [13616512,177180822] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,0,163828678,352016561] ++ List.replicate 46 0 ++ [7169551,177180822] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,0,160541625,352016561] ++ List.replicate 46 0 ++ [3882498,177180822] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 ([0,0,0,153838526,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 ([0,0,0,132670357,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 ([0,0,0,117645515,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 ([0,0,0,109850040,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 ([0,0,0,93677334,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 ([0,0,0,85293767,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 ([0,0,0,72337890,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 ([0,0,0,45016007,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 ([0,0,0,40274768,352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 4 0 ++ [352016561] ++ List.replicate 47 0 ++ [177180822] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 68 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(352016561,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 68 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 68 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 68 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 68 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 68 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 68 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 68 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 68 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 68 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 68 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 68 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 68 base 69 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 68 base 69 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 68 base 69 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 68 base 69 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 68 base 69 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 68 base 69 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 68 base 69 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 68 base 69 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 68 base 69 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 68 base 69 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 68 base 69 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 68 base 69 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 68 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 68 base 69 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 68 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 68 base 69 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 68 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 68 base 69 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 68 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 68 base 69 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 68 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 68 base 69 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 68 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 68 base 69 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 68 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 68 base 69 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 68 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 68 base 69 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 68 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 68 base 69 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 68 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 68 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 68 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 68 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 68 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 68 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 68 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 68 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 68 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 68 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 68 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 68 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 68 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 68 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 68 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 68 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 68 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 68 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 68 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 68 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 68 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 68 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 68 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 68 base 1 dd1 xx1=true ∧ validChain [(352016561,0)] xx1=true :=
  linkRules 68 base ds1 dd2 xs1 xx2 [(352016561,0)] cc1 ss1 both2
theorem compatible_data : compatible 68 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(352016561,0)] steps=true := both1.2
end R149
