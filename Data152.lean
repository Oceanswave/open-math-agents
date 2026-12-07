import CaseCommon
import LinkRules
namespace R152
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318, 940538346, 1021192007]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([395068603,395072441])
def s2 : Shape := mk 61 ([395060855,395068654,395072441])
def s3 : Shape := mk 119 ([395049200,395060964,395068712,395072441])
def s4 : Shape := mk 348 ([395035303,395049538,395061251,395068941,395072441])
def s5 : Shape := mk 543 ([395015514,395035836,395050020,395061675,395069136,395072441])
def s6 : Shape := mk 1166 ([394983803,395016670,395036941,395051067,395062493,395069759,395072441])
def s7 : Shape := mk 2947 ([394936261,394986740,395019556,395039769,395053666,395064897,395071540,395072441])
def s8 : Shape := mk 3848 ([394882418,394940099,394990527,395023285,395043269,395056971,395067579,395072441,156016169])
def s9 : Shape := mk 7809 ([394806264,394890217,394947847,394998217,395030746,395050535,395063614,395072441,131493397,156016169])
def s10 : Shape := mk 11774 ([394712156,394818028,394901930,394959502,395009643,395041977,395061143,395072441,105526673,131497362,156016169])
def s11 : Shape := mk 14245 ([394608075,394726391,394832212,394916056,394973399,395023345,395055056,395072441,78814885,105533109,131499833,156016169])
def s12 : Shape := mk 20332 ([394466115,394628397,394746662,394852425,394936040,394993188,395042511,395072441,48126672,78827408,105541667,131505920,156016169])
def s13 : Shape := mk 32877 ([394301249,394498982,394661213,394779420,394884954,394968374,395024899,395072441,11147574,48151740,78848511,105560299,131518465,156016169])
def s14 : Shape := mk 50489 ([394090312,394351728,394549410,394711583,394829561,394934900,395017697,395072441,0,11190254,48190455,78884755,105590456,131536077,156016169])
def s15 : Shape := mk 57691 ([393779131,394147993,394409358,394606982,394768926,394886709,394991425,395072441,0,0,11236171,48233901,78922114,105615270,131543279,156016169])
def s16 : Shape := mk 83963 ([393429509,393863084,394231895,394493202,394690597,394852346,394969506,395072441,0,0,0,11305889,48297532,78973200,105648744,131569551,156016169])
def s17 : Shape := mk 105882 ([393066429,393535381,393968905,394337658,394598736,394795936,394957062,395072441] ++ List.replicate 4 0 ++ [11391439,48370537,79028593,105696935,131591470,156016169])
def s18 : Shape := mk 118326 ([392638590,393184745,393653646,394087112,394455636,394716519,394913096,395072441] ++ List.replicate 5 0 ++ [11476888,48438374,79089228,105731298,131603914,156016169])
def s19 : Shape := mk 162292 ([392212723,392800872,393346976,393815819,394249056,394617385,394877645,395072441] ++ List.replicate 6 0 ++ [11588691,48542975,79167557,105787708,131647880,156016169])
def s20 : Shape := mk 197743 ([391731102,392410456,392998554,393544600,394013214,394446256,394813962,395072441] ++ List.replicate 7 0 ++ [11728743,48656755,79259418,105867125,131683331,156016169])
def s21 : Shape := mk 261426 ([390908592,391992518,392671821,393259861,393805678,394274097,394706516,395072441] ++ List.replicate 8 0 ++ [11906206,48812299,79402518,105966259,131747014,156016169])
def s22 : Shape := mk 368872 ([390050381,391277454,392361329,393040574,393628385,394174007,394641803,395072441] ++ List.replicate 9 0 ++ [12169196,49062845,79609098,106137388,131854460,156016169])
def s23 : Shape := mk 433585 ([389016152,390483956,391710978,392794795,393473811,394061427,394606426,395072441] ++ List.replicate 10 0 ++ [12484455,49334138,79844940,106309547,131919173,156016169])
def s24 : Shape := mk 468962 ([387929693,389485104,390952857,392179821,393263409,393942230,394529223,395072441] ++ List.replicate 11 0 ++ [12791125,49605357,80052476,106409637,131954550,156016169])
def s25 : Shape := mk 546165 ([386422173,388475848,390031208,391498903,392725638,393809031,394487229,395072441] ++ List.replicate 12 0 ++ [13139547,49890096,80229769,106522217,132031753,156016169])
def s26 : Shape := mk 588159 ([384844142,387010322,389063946,390619248,392086714,393313254,394396024,395072441] ++ List.replicate 13 0 ++ [13466280,50109383,80384343,106641414,132073747,156016169])
def s27 : Shape := mk 679364 ([382991951,385523496,387689625,389743191,391298264,392765535,393991452,395072441] ++ List.replicate 14 0 ++ [13776772,50355162,80594745,106774613,132164952,156016169])
def s28 : Shape := mk 1083936 ([381134588,384075877,386607371,388773442,390826779,392381657,393848305,395072441] ++ List.replicate 15 0 ++ [14427123,50970136,81132516,107270390,132569524,156016169])
def s29 : Shape := mk 1227083 ([379120853,382361661,385302899,387834335,390000177,392053319,393607574,395072441] ++ List.replicate 16 0 ++ [15185244,51651054,81771440,107818109,132712671,156016169])
def s30 : Shape := mk 1467814 ([376856396,380588657,383829414,386770594,389301801,391467448,393519967,395072441] ++ List.replicate 17 0 ++ [16106893,52530709,82559890,108201987,132953402,156016169])
def s31 : Shape := mk 1555421 ([374134210,378411807,382144017,385384716,388325667,390856679,393021703,395072441] ++ List.replicate 18 0 ++ [17074155,53406766,83031375,108530325,133041009,156016169])
def s32 : Shape := mk 2053685 ([371715882,376187885,380465431,384197583,387438053,390378809,392909198,395072441] ++ List.replicate 19 0 ++ [18448476,54376515,83857977,109116196,133539273,156016169])
def s33 : Shape := mk 2166190 ([368336808,373882062,378354014,382631502,386363425,389603700,392543833,395072441] ++ List.replicate 20 0 ++ [19530730,55315622,84556353,109726965,133651778,156016169])
def s34 : Shape := mk 2531555 ([365087163,370868353,376413556,380885450,385162709,388894437,392134089,395072441] ++ List.replicate 21 0 ++ [20835202,56379363,85532487,110204835,134017143,156016169])
def s35 : Shape := mk 2941299 ([361752885,368028452,373809591,379354736,383826401,388103465,391834570,395072441] ++ List.replicate 22 0 ++ [22308687,57765241,86420101,110979944,134426887,156016169])
def s36 : Shape := mk 3240818 ([358459373,364993693,371269209,377050290,382595206,387066676,391343117,395072441] ++ List.replicate 23 0 ++ [23994084,58952374,87494729,111689207,134726406,156016169])
def s37 : Shape := mk 3732271 ([353932813,362191634,368725903,375001361,380782213,386326934,390797781,395072441] ++ List.replicate 24 0 ++ [25672670,60518455,88695445,112480179,135217859,156016169])
def s38 : Shape := mk 4277607 ([347906364,358210410,366469180,373003391,379278620,385059277,390603375,395072441] ++ List.replicate 25 0 ++ [27784087,62264507,90031753,113516968,135763195,156016169])
def s39 : Shape := mk 4472013 ([341314886,352378367,362682362,370941074,377475056,383750090,389530124,395072441] ++ List.replicate 26 0 ++ [29724545,63795221,91262948,114256710,135957601,156016169])
def s40 : Shape := mk 5545264 ([335401573,346860140,357923570,368227507,376485990,383019777,389294188,395072441] ++ List.replicate 27 0 ++ [32328510,66099667,93075941,115524367,137030852,156016169])
def s41 : Shape := mk 5781200 ([328902375,341182763,352641279,363704651,374008359,382266647,388799811,395072441] ++ List.replicate 28 0 ++ [34868892,68148596,94579534,116833554,137266788,156016169])
def s42 : Shape := mk 6275577 ([321582916,335177942,347458279,358916737,369979880,380283393,388541058,395072441] ++ List.replicate 28 0 ++ [2165503,37412198,70146566,96383098,117563867,137761165,156016169])
def s43 : Shape := mk 6534330 ([314061402,328117236,341712211,353992490,365450719,376513667,386816557,395072441] ++ List.replicate 29 0 ++ [4967562,39668921,72208883,97372164,118316997,138019918,156016169])
def s44 : Shape := mk 8258831 ([305782208,322320223,336376006,349970923,362250973,373709007,384771332,395072441] ++ List.replicate 30 0 ++ [8948786,43455739,74922450,99849795,120300251,139744419,156016169])
def s45 : Shape := mk 10304056 ([297909304,316086254,332624218,346679943,360274631,372554486,384011897,395072441] ++ List.replicate 31 0 ++ [14780829,48214531,79445306,103878274,124069977,141789644,156016169])
def s46 : Shape := mk 11063491 ([289038001,308972785,327149684,343687590,357743086,371337579,383616811,395072441] ++ List.replicate 32 0 ++ [20299056,53496822,84233220,108407435,126874637,142549079,156016169])
def s47 : Shape := mk 11458577 ([278679435,300496568,320431301,338608142,355145819,369201120,382794990,395072441] ++ List.replicate 33 0 ++ [25976433,58679822,89157467,111607181,128029158,142944165,156016169])
def s48 : Shape := mk 12280398 ([268486581,290959823,312776905,332711580,350888192,367425674,381480352,395072441] ++ List.replicate 34 0 ++ [31981254,64425890,93179034,113583523,129246065,143765986,156016169])
def s49 : Shape := mk 13595036 ([257551036,282081607,304554798,326371822,346306268,364482685,381019544,395072441] ++ List.replicate 34 0 ++ [5584936,39041960,69762095,96470014,116115068,131382524,145080624,156016169])
def s50 : Shape := mk 14055844 ([245628382,271606870,296137390,318610523,340427318,360361569,378537363,395072441] ++ List.replicate 35 0 ++ [13106450,44838973,73513883,99462367,118712335,133157970,145541432,156016169])
def s51 : Shape := mk 16538025 ([235440374,262166397,288144834,312675296,335148200,356964800,376898428,395072441] ++ List.replicate 36 0 ++ [21385644,51072942,78988417,104541815,122969962,136100959,148023613,156016169])
def s52 : Shape := mk 18176960 ([222908789,253617324,280343296,306321675,330851908,353324617,375140594,395072441] ++ List.replicate 37 0 ++ [29258548,58186411,85706800,110438377,127551886,140222075,149662548,156016169])
def s53 : Shape := mk 19934794 ([205831608,242843573,273552057,300277971,326256121,350786159,373258245,395072441] ++ List.replicate 37 0 ++ [7118179,38129851,66662628,93361196,116778135,133430836,143618844,151420382,156016169])
def s54 : Shape := mk 21817143 ([188669785,227648741,264660655,295369081,322094766,348072721,372602136,395072441] ++ List.replicate 38 0 ++ [17871831,48488417,76199373,101583303,124539434,138709954,147259027,153302731,156016169])
def s55 : Shape := mk 22473252 ([171151683,211143027,250121932,287133788,317841985,344567475,370544807,395072441] ++ List.replicate 39 0 ++ [28886506,58681271,85077589,110000711,130474661,143006246,149797485,153958840,156016169])
def s56 : Shape := mk 24530581 ([153607101,195682254,235673547,274652394,311664021,342372023,369096890,395072441] ++ List.replicate 39 0 ++ [3402034,41136689,69616816,95552326,117993267,136828282,147602033,152510923,156016169,0])
def s57 : Shape := mk 25978498 ([129570546,179585589,221660691,261651926,300630544,337641976,368349355,395072441] ++ List.replicate 40 0 ++ [17100134,53520151,81539470,104992799,125794805,142871986,151763388,156016169,0,0])
def s58 : Shape := mk 26726033 ([102555255,156296569,206311561,248386605,288377611,327356034,364366843,395072441] ++ List.replicate 41 0 ++ [30231131,66190340,91727478,113541872,132586044,147780876,156016169,0,0,0])
def s59 : Shape := mk 30708545 ([72854103,133263790,187005053,237019987,279094802,319085613,358063413,395072441] ++ List.replicate 41 0 ++ [7198352,46883832,80360860,104259063,124315623,141477446,156016169] ++ List.replicate 4 0)
def s60 : Shape := mk 37011975 ([48051563,109866068,170275704,224016909,274031614,316106234,356096422,395072441] ++ List.replicate 42 0 ++ [30154483,67357782,99195875,121336244,139510455,156016169] ++ List.replicate 5 0)
def s61 : Shape := mk 38978966 ([22333017,87030519,148844973,209254551,262995527,313010037,355084034,395072441] ++ List.replicate 42 0 ++ [8723752,52595424,88159788,118240047,138498067,156016169] ++ List.replicate 6 0)
def s62 : Shape := mk 39991354 ([0,62324361,127021812,188836208,249245557,302986338,353000225,395072441] ++ List.replicate 43 0 ++ [32177081,74409818,108216348,136414258,156016169] ++ List.replicate 7 0)
def s63 : Shape := mk 42075163 ([0,35189890,104399463,169096856,230911023,291320177,345060335,395072441] ++ List.replicate 43 0 ++ [12437729,56075284,96550187,128474368,156016169] ++ List.replicate 8 0)
def s64 : Shape := mk 50015053 ([0,9616915,85204882,154414397,219111561,280925533,341334064,395072441] ++ List.replicate 44 0 ++ [44275822,86155543,124748097,156016169] ++ List.replicate 9 0)
def s65 : Shape := mk 53741324 ([0,0,63358178,138946087,208155373,272852342,334665691,395072441] ++ List.replicate 44 0 ++ [33319634,78082352,118079724,156016169] ++ List.replicate 10 0)
def s66 : Shape := mk 60409697 ([0,0,43114214,123767756,199355436,268564527,333260873,395072441] ++ List.replicate 44 0 ++ [24519697,73794537,116674906,156016169] ++ List.replicate 11 0)
def s67 : Shape := mk 61814515 ([0,0,18958992,104928610,185581923,261169408,330377876,395072441] ++ List.replicate 44 0 ++ [10746184,66399418,113791909,156016169] ++ List.replicate 12 0)
def s68 : Shape := mk 64697512 ([0,0,0,83656385,169625774,250278892,325865754,395072441] ++ List.replicate 45 0 ++ [55508902,109279787,156016169] ++ List.replicate 13 0)
def s69 : Shape := mk 69209634 ([0,0,0,63209091,152865671,238834865,319487360,395072441] ++ List.replicate 45 0 ++ [44064875,102901393,156016169] ++ List.replicate 14 0)
def s70 : Shape := mk 75588028 ([0,0,0,43388598,138796771,228453156,314421727,395072441] ++ List.replicate 45 0 ++ [33683166,97835760,156016169] ++ List.replicate 15 0)
def s71 : Shape := mk 80653661 ([0,0,0,20539772,124041911,219449889,309105651,395072441] ++ List.replicate 45 0 ++ [24679899,92519684,156016169] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 (List.replicate 4 0 ++ [106509161,210011105,305418460,395072441] ++ List.replicate 45 0 ++ [15241115,88832493,156016169] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 (List.replicate 4 0 ++ [88428749,196165546,299666867,395072441] ++ List.replicate 45 0 ++ [1395556,83080900,156016169] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 (List.replicate 4 0 ++ [67241716,183836727,291572901,395072441] ++ List.replicate 46 0 ++ [74986934,156016169] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 (List.replicate 4 0 ++ [42320600,170743660,287338048,395072441] ++ List.replicate 46 0 ++ [70752081,156016169] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 (List.replicate 4 0 ++ [19164723,150057397,278479834,395072441] ++ List.replicate 46 0 ++ [61893867,156016169] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 (List.replicate 5 0 ++ [135759734,266651785,395072441] ++ List.replicate 46 0 ++ [50065818,156016169] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 (List.replicate 5 0 ++ [120403549,264182171,395072441] ++ List.replicate 46 0 ++ [47596204,156016169] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 (List.replicate 5 0 ++ [104829578,251295600,395072441] ++ List.replicate 46 0 ++ [34709633,156016169] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 (List.replicate 5 0 ++ [93853600,248608200,395072441] ++ List.replicate 46 0 ++ [32022233,156016169] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 (List.replicate 5 0 ++ [79847163,240319622,395072441] ++ List.replicate 46 0 ++ [23733655,156016169] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 (List.replicate 5 0 ++ [65257249,234601763,395072441] ++ List.replicate 46 0 ++ [18015796,156016169] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 (List.replicate 5 0 ++ [43989604,225729708,395072441] ++ List.replicate 46 0 ++ [9143741,156016169] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 (List.replicate 5 0 ++ [25147053,213334118,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 (List.replicate 5 0 ++ [15413039,206887157,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 (List.replicate 5 0 ++ [5422887,203600104,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 (List.replicate 6 0 ++ [196897005,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 (List.replicate 6 0 ++ [175728836,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 (List.replicate 6 0 ++ [160703994,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 (List.replicate 6 0 ++ [152908519,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 (List.replicate 6 0 ++ [136735813,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 (List.replicate 6 0 ++ [128352246,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 (List.replicate 6 0 ++ [115396369,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 (List.replicate 6 0 ++ [88074486,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 (List.replicate 6 0 ++ [83333247,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 6 0 ++ [38149689,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 6 0 ++ [22050281,395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 7 0 ++ [395072441] ++ List.replicate 47 0 ++ [156016169] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 71 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(395072441,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 71 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 71 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 71 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 71 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 71 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 71 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 71 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 71 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 71 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 71 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 71 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 71 base 72 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 71 base 72 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 71 base 72 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 71 base 72 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 71 base 72 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 71 base 72 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 71 base 72 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 71 base 72 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 71 base 72 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 71 base 72 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 71 base 72 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 71 base 72 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 71 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 71 base 72 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 71 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 71 base 72 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 71 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 71 base 72 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 71 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 71 base 72 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 71 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 71 base 72 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 71 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 71 base 72 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 71 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 71 base 72 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 71 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 71 base 72 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 71 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 71 base 72 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 71 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 71 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 71 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 71 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 71 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 71 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 71 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 71 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 71 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 71 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 71 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 71 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 71 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 71 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 71 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 71 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 71 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 71 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 71 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 71 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 71 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 71 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 71 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 71 base 1 dd1 xx1=true ∧ validChain [(395072441,0)] xx1=true :=
  linkRules 71 base ds1 dd2 xs1 xx2 [(395072441,0)] cc1 ss1 both2
theorem compatible_data : compatible 71 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(395072441,0)] steps=true := both1.2
end R152
