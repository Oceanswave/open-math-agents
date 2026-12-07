import CaseCommon
import LinkRules
namespace R150
open PrimeFourthWindows FullCountInput
def bases : List ℕ := [0, 10, 71, 190, 538, 1081, 2247, 5194, 9042, 16851, 28625, 42870, 63202, 96079, 146568, 204259, 288222, 394104, 512430, 674722, 872465, 1133891, 1502763, 1936348, 2405310, 2951475, 3539634, 4218998, 5302934, 6530017, 7997831, 9553252, 11606937, 13773127, 16304682, 19245981, 22486799, 26219070, 30496677, 34968690, 40513954, 46295154, 52570731, 59105061, 67363892, 77667948, 88731439, 100190016, 112470414, 126065450, 140121294, 156659319, 174836279, 194771073, 216588216, 239061468, 263592049, 289570547, 316296580, 347005125, 384017100, 422996066, 462987420, 505062583, 555077636, 608818960, 669228657, 731043172, 795740684, 864950318]
def base (k : ℕ) := bases[k]?.getD 0
private def mk (d : ℕ) (caps : List ℕ) : Shape := caps.zip (0::(FullCountInput.inputs.map fun w => d-w))
def s1 : Shape := mk 10 ([390993828,390994984])
def s2 : Shape := mk 61 ([390990942,390993879,390994984])
def s3 : Shape := mk 119 ([390987213,390991051,390993937,390994984])
def s4 : Shape := mk 348 ([390979752,390987551,390991338,390994166,390994984])
def s5 : Shape := mk 543 ([390968521,390980285,390988033,390991762,390994361,390994984])
def s6 : Shape := mk 1166 ([390955442,390969677,390981390,390989080,390992580,390994984,196224994])
def s7 : Shape := mk 2947 ([390938057,390958379,390972563,390984218,390991679,390994984,174410798,196224994])
def s8 : Shape := mk 3848 ([390909028,390941895,390962166,390976292,390987718,390994984,151941394,174411699,196224994])
def s9 : Shape := mk 7809 ([390866348,390916827,390949643,390969856,390983753,390994984,127418622,151946256,174415660,196224994])
def s10 : Shape := mk 11774 ([390820431,390878112,390928540,390961298,390981282,390994984,101451898,127427449,151954182,174419625,196224994])
def s11 : Shape := mk 14245 ([390750713,390834666,390892296,390942666,390975195,390994984,74740110,101463196,127437846,151960618,174422096,196224994])
def s12 : Shape := mk 20332 ([390665163,390771035,390854937,390912509,390962650,390994984,44051897,74757495,101479680,127450369,151969176,174428183,196224994])
def s13 : Shape := mk 32877 ([390579714,390698030,390803851,390887695,390945038,390994984,7072799,44081827,74786524,101504748,127471472,151987808,174440728,196224994])
def s14 : Shape := mk 50489 ([390467911,390630193,390748458,390854221,390937836,390994984,0,7120341,44128468,74829204,101543463,127507716,152017965,174458340,196224994])
def s15 : Shape := mk 57691 ([390327859,390525592,390687823,390806030,390911564,390994984,0,0,7174184,44178350,74875121,101586909,127545075,152042779,174465542,196224994])
def s16 : Shape := mk 83963 ([390150396,390411812,390609494,390771667,390889645,390994984,0,0,0,7250338,44250539,74944839,101650540,127596161,152076253,174491814,196224994])
def s17 : Shape := mk 105882 ([389887406,390256268,390517633,390715257,390877201,390994984] ++ List.replicate 4 0 ++ [7344446,44342176,75030389,101723545,127651554,152124444,174513733,196224994])
def s18 : Shape := mk 118326 ([389572147,390005722,390374533,390635840,390833235,390994984] ++ List.replicate 5 0 ++ [7448527,44440170,75115838,101791382,127712189,152158807,174526177,196224994])
def s19 : Shape := mk 162292 ([389265477,389734429,390167953,390536706,390797784,390994984] ++ List.replicate 6 0 ++ [7590487,44569585,75227641,101895983,127790518,152215217,174570143,196224994])
def s20 : Shape := mk 197743 ([388917055,389463210,389932111,390365577,390734101,390994984] ++ List.replicate 7 0 ++ [7755353,44716839,75367693,102009763,127882379,152294634,174605594,196224994])
def s21 : Shape := mk 261426 ([388590322,389178471,389724575,390193418,390626655,390994984] ++ List.replicate 8 0 ++ [7966290,44920574,75545156,102165307,128025479,152393768,174669277,196224994])
def s22 : Shape := mk 368872 ([388279830,388959184,389547282,390093328,390561942,390994984] ++ List.replicate 9 0 ++ [8277471,45205483,75808146,102415853,128232059,152564897,174776723,196224994])
def s23 : Shape := mk 433585 ([387629479,388713405,389392708,389980748,390526565,390994984] ++ List.replicate 10 0 ++ [8627093,45533186,76123405,102687146,128467901,152737056,174841436,196224994])
def s24 : Shape := mk 468962 ([386871358,388098431,389182306,389861551,390449362,390994984] ++ List.replicate 11 0 ++ [8990173,45883822,76430075,102958365,128675437,152837146,174876813,196224994])
def s25 : Shape := mk 546165 ([385949709,387417513,388644535,389728352,390407368,390994984] ++ List.replicate 12 0 ++ [9418012,46267695,76778497,103243104,128852730,152949726,174954016,196224994])
def s26 : Shape := mk 588159 ([384982447,386537858,388005611,389232575,390316163,390994984] ++ List.replicate 13 0 ++ [9843879,46658111,77105230,103462391,129007304,153068923,174996010,196224994])
def s27 : Shape := mk 679364 ([383608126,385661801,387217161,388684856,389911591,390994984] ++ List.replicate 14 0 ++ [10325500,47076049,77415722,103708170,129217706,153202122,175087215,196224994])
def s28 : Shape := mk 1083936 ([382525872,384692052,386745676,388300978,389768444,390994984] ++ List.replicate 15 0 ++ [11148010,47791113,78066073,104323144,129755477,153697899,175491787,196224994])
def s29 : Shape := mk 1227083 ([381221400,383752945,385919074,387972640,389527713,390994984] ++ List.replicate 16 0 ++ [12006221,48584611,78824194,105004062,130394401,154245618,175634934,196224994])
def s30 : Shape := mk 1467814 ([379747915,382689204,385220698,387386769,389440106,390994984] ++ List.replicate 17 0 ++ [13040450,49583463,79745843,105883717,131182851,154629496,175875665,196224994])
def s31 : Shape := mk 1555421 ([378062518,381303326,384244564,386776000,388941842,390994984] ++ List.replicate 18 0 ++ [14126909,50592719,80713105,106759774,131654336,154957834,175963272,196224994])
def s32 : Shape := mk 2053685 ([376383932,380116193,383356950,386298130,388829337,390994984] ++ List.replicate 19 0 ++ [15634429,52058245,82087426,107729523,132480938,155543705,176461536,196224994])
def s33 : Shape := mk 2166190 ([374272515,378550112,382282322,385523021,388463972,390994984] ++ List.replicate 20 0 ++ [17212460,53545071,83169680,108668630,133179314,156154474,176574041,196224994])
def s34 : Shape := mk 2531555 ([372332057,376804060,381081606,384813758,388054228,390994984] ++ List.replicate 21 0 ++ [19064651,54992690,84474152,109732371,134155448,156632344,176939406,196224994])
def s35 : Shape := mk 2941299 ([369728092,375273346,379745298,384022786,387754709,390994984] ++ List.replicate 22 0 ++ [20922014,56706906,85947637,111118249,135043062,157407453,177349150,196224994])
def s36 : Shape := mk 3240818 ([367187710,372968900,378514103,382985997,387263256,390994984] ++ List.replicate 23 0 ++ [22935749,58479910,87633034,112305382,136117690,158116716,177648669,196224994])
def s37 : Shape := mk 3732271 ([364644404,370919971,376701110,382246255,386717920,390994984] ++ List.replicate 24 0 ++ [25200206,60656760,89311620,113871463,137318406,158907688,178140122,196224994])
def s38 : Shape := mk 4277607 ([362387681,368922001,375197517,380978598,386523514,390994984] ++ List.replicate 25 0 ++ [27922392,62880682,91423037,115617515,138654714,159944477,178685458,196224994])
def s39 : Shape := mk 4472013 ([358600863,366859684,373393953,379669411,385450263,390994984] ++ List.replicate 26 0 ++ [30340720,65186505,93363495,117148229,139885909,160684219,178879864,196224994])
def s40 : Shape := mk 5545264 ([353842071,364146117,372404887,378939098,385214327,390994984] ++ List.replicate 27 0 ++ [33719794,68200214,95967460,119452675,141698902,161951876,179953115,196224994])
def s41 : Shape := mk 5781200 ([348559780,359623261,369927256,378185968,384719950,390994984] ++ List.replicate 27 0 ++ [522028,36969439,71040115,98507842,121501604,143202495,163261063,180189051,196224994])
def s42 : Shape := mk 6275577 ([343376780,354835347,365898777,376202714,384461197,390994984] ++ List.replicate 28 0 ++ [4266050,40303717,74074874,101051148,123499574,145006059,163991376,180683428,196224994])
def s43 : Shape := mk 6534330 ([337630712,349911100,361369616,372432988,382736696,390994984] ++ List.replicate 29 0 ++ [7859081,43597229,76876933,103307871,125561891,145995125,164744506,180942181,196224994])
def s44 : Shape := mk 8258831 ([332294507,345889533,358169870,369628328,380691471,390994984] ++ List.replicate 30 0 ++ [12877094,48123789,80858157,107094689,128275458,148472756,166727760,182666682,196224994])
def s45 : Shape := mk 10304056 ([328542719,342598553,356193528,368473807,379932036,390994984] ++ List.replicate 31 0 ++ [19448879,54150238,86690200,111853481,132798314,152501235,170497486,184711907,196224994])
def s46 : Shape := mk 11063491 ([323068185,339606200,353661983,367256900,379536950,390994984] ++ List.replicate 32 0 ++ [26234763,60741716,92208427,117135772,137586228,157030396,173302146,185471342,196224994])
def s47 : Shape := mk 11458577 ([316349802,334526752,351064716,365120441,378715129,390994984] ++ List.replicate 33 0 ++ [33221327,66655029,97885804,122318772,142510475,160230142,174456667,185866428,196224994])
def s48 : Shape := mk 12280398 ([308695406,328630190,346807089,363344995,377400491,390994984] ++ List.replicate 33 0 ++ [5510371,39956461,73154227,103890625,128064840,146532042,162206484,175673574,186688249,196224994])
def s49 : Shape := mk 13595036 ([300473299,322290432,342225165,360402006,376939683,390994984] ++ List.replicate 34 0 ++ [13560143,47770297,80473686,110951331,133401045,149823022,164738029,177810033,188002887,196224994])
def s50 : Shape := mk 14055844 ([292055891,314529133,336346215,356280890,374457502,390994984] ++ List.replicate 35 0 ++ [21834787,55550564,87995200,116748344,137152833,152815375,167335296,179585479,188463695,196224994])
def s51 : Shape := mk 16538025 ([284063335,308593906,331067097,352884121,372818567,390994984] ++ List.replicate 36 0 ++ [32097235,65554259,96274394,122982313,142627367,157894823,171592923,182528468,190945876,196224994])
def s52 : Shape := mk 18176960 ([276261797,302240285,326770805,349243938,371060733,390994984] ++ List.replicate 36 0 ++ [8199032,43739865,75472388,104147298,130095782,149345750,163791385,176174847,186649584,192584811,196224994])
def s53 : Shape := mk 19934794 ([269470558,296196581,322175018,346705480,369178384,390994984] ++ List.replicate 37 0 ++ [21599496,55415828,85103126,113018601,138571999,157000146,170131143,182053797,190046353,194342645,196224994])
def s54 : Shape := mk 21817143 ([260579156,291287691,318013663,343992042,368522275,390994984] ++ List.replicate 38 0 ++ [35157808,66928915,95856778,123377167,148108744,165222253,177892442,187332915,193686536,196224994,0])
def s55 : Shape := mk 22473252 ([246040433,283052398,313760882,340486796,366464946,390994984] ++ List.replicate 38 0 ++ [7616007,47327004,78338676,106871453,133570021,156986960,173639661,183827669,191629207,196224994,0,0])
def s56 : Shape := mk 24530581 ([231592048,270571004,307582918,338291344,365017029,390994984] ++ List.replicate 39 0 ++ [21842532,60794094,91410680,119121636,144505566,167461697,181632217,190181290,196224994,0,0,0])
def s57 : Shape := mk 25978498 ([217579192,257570536,296549441,333561297,364269494,390994984] ++ List.replicate 40 0 ++ [36757539,75314015,105108780,131505098,156428220,176902170,189433755,196224994] ++ List.replicate 4 0)
def s58 : Shape := mk 26726033 ([202230062,244305215,284296508,323275355,360286982,390994984] ++ List.replicate 40 0 ++ [9742248,52024995,89759650,118239777,144175287,166616228,185451243,196224994] ++ List.replicate 5 0)
def s59 : Shape := mk 30708545 ([182923554,232938597,275013699,315004934,353983552,390994984] ++ List.replicate 41 0 ++ [28992216,70453142,106873159,134892478,158345807,179147813,196224994] ++ List.replicate 6 0)
def s60 : Shape := mk 37011975 ([166194205,219935519,269950511,312025555,352016561,390994984] ++ List.replicate 41 0 ++ [5594494,53723793,93870081,129829290,155366428,177180822,196224994] ++ List.replicate 7 0)
def s61 : Shape := mk 38978966 ([144763474,205173161,258914424,308929358,351004173,390994984] ++ List.replicate 42 0 ++ [32293062,79107723,118793203,152270231,176168434,196224994] ++ List.replicate 8 0)
def s62 : Shape := mk 39991354 ([122940313,184754818,245164454,298905659,348920364,390994984] ++ List.replicate 42 0 ++ [10469901,58689380,105043233,142246532,174084625,196224994] ++ List.replicate 9 0)
def s63 : Shape := mk 42075163 ([100317964,165015466,226829920,287239498,340980474,390994984] ++ List.replicate 43 0 ++ [38950028,86708699,130580371,166144735,196224994] ++ List.replicate 10 0)
def s64 : Shape := mk 50015053 ([81123383,150333007,215030458,276844854,337254203,390994984] ++ List.replicate 43 0 ++ [24267569,74909237,120185727,162418464,196224994] ++ List.replicate 11 0)
def s65 : Shape := mk 53741324 ([59276679,134864697,204074270,268771663,330585830,390994984] ++ List.replicate 43 0 ++ [8799259,63953049,112112536,155750091,196224994] ++ List.replicate 12 0)
def s66 : Shape := mk 60409697 ([39032715,119686366,195274333,264483848,329181012,390994984] ++ List.replicate 44 0 ++ [55153112,107824721,154345273,196224994] ++ List.replicate 13 0)
def s67 : Shape := mk 61814515 ([14877493,100847220,181500820,257088729,326298015,390994984] ++ List.replicate 44 0 ++ [41379599,100429602,151462276,196224994] ++ List.replicate 14 0)
def s68 : Shape := mk 64697512 ([0,79574995,165544671,246198213,321785893,390994984] ++ List.replicate 44 0 ++ [25423450,89539086,146950154,196224994] ++ List.replicate 15 0)
def s69 : Shape := mk 69209634 ([0,59127701,148784568,234754186,315407499,390994984] ++ List.replicate 44 0 ++ [8663347,78095059,140571760,196224994] ++ List.replicate 16 0)
def s70 : Shape := mk 75588028 ([0,39307208,134715668,224372477,310341866,390994984] ++ List.replicate 45 0 ++ [67713350,135506127,196224994] ++ List.replicate 16 0)
def s71 : Shape := mk 80653661 ([0,16458382,119960808,215369210,305025790,390994984] ++ List.replicate 45 0 ++ [58710083,130190051,196224994] ++ List.replicate 16 0)
def s72 : Shape := mk 85969737 ([0,0,102428058,205930426,301338599,390994984] ++ List.replicate 45 0 ++ [49271299,126502860,196224994] ++ List.replicate 16 0)
def s73 : Shape := mk 89656928 ([0,0,84347646,192084867,295587006,390994984] ++ List.replicate 45 0 ++ [35425740,120751267,196224994] ++ List.replicate 16 0)
def s74 : Shape := mk 95408521 ([0,0,63160613,179756048,287493040,390994984] ++ List.replicate 45 0 ++ [23096921,112657301,196224994] ++ List.replicate 16 0)
def s75 : Shape := mk 103502487 ([0,0,38239497,166662981,283258187,390994984] ++ List.replicate 45 0 ++ [10003854,108422448,196224994] ++ List.replicate 16 0)
def s76 : Shape := mk 107737340 ([0,0,15083620,145976718,274399973,390994984] ++ List.replicate 46 0 ++ [99564234,196224994] ++ List.replicate 16 0)
def s77 : Shape := mk 116595554 ([0,0,0,131679055,262571924,390994984] ++ List.replicate 46 0 ++ [87736185,196224994] ++ List.replicate 16 0)
def s78 : Shape := mk 128423603 ([0,0,0,116322870,260102310,390994984] ++ List.replicate 46 0 ++ [85266571,196224994] ++ List.replicate 16 0)
def s79 : Shape := mk 130893217 ([0,0,0,100748899,247215739,390994984] ++ List.replicate 46 0 ++ [72380000,196224994] ++ List.replicate 16 0)
def s80 : Shape := mk 143779788 ([0,0,0,89772921,244528339,390994984] ++ List.replicate 46 0 ++ [69692600,196224994] ++ List.replicate 16 0)
def s81 : Shape := mk 146467188 ([0,0,0,75766484,236239761,390994984] ++ List.replicate 46 0 ++ [61404022,196224994] ++ List.replicate 16 0)
def s82 : Shape := mk 154755766 ([0,0,0,61176570,230521902,390994984] ++ List.replicate 46 0 ++ [55686163,196224994] ++ List.replicate 16 0)
def s83 : Shape := mk 160473625 ([0,0,0,39908925,221649847,390994984] ++ List.replicate 46 0 ++ [46814108,196224994] ++ List.replicate 16 0)
def s84 : Shape := mk 169345680 ([0,0,0,21066374,209254257,390994984] ++ List.replicate 46 0 ++ [34418518,196224994] ++ List.replicate 16 0)
def s85 : Shape := mk 181741270 ([0,0,0,11332360,202807296,390994984] ++ List.replicate 46 0 ++ [27971557,196224994] ++ List.replicate 16 0)
def s86 : Shape := mk 188188231 ([0,0,0,1342208,199520243,390994984] ++ List.replicate 46 0 ++ [24684504,196224994] ++ List.replicate 16 0)
def s87 : Shape := mk 191475284 (List.replicate 4 0 ++ [192817144,390994984] ++ List.replicate 46 0 ++ [17981405,196224994] ++ List.replicate 16 0)
def s88 : Shape := mk 198178383 (List.replicate 4 0 ++ [171648975,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s89 : Shape := mk 219346552 (List.replicate 4 0 ++ [156624133,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s90 : Shape := mk 234371394 (List.replicate 4 0 ++ [148828658,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s91 : Shape := mk 242166869 (List.replicate 4 0 ++ [132655952,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s92 : Shape := mk 258339575 (List.replicate 4 0 ++ [124272385,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s93 : Shape := mk 266723142 (List.replicate 4 0 ++ [111316508,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s94 : Shape := mk 279679019 (List.replicate 4 0 ++ [83994625,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s95 : Shape := mk 307000902 (List.replicate 4 0 ++ [79253386,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s96 : Shape := mk 311742141 (List.replicate 4 0 ++ [34069828,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s97 : Shape := mk 356925699 (List.replicate 4 0 ++ [17970420,390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s98 : Shape := mk 373025107 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s99 : Shape := mk 401060175 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s100 : Shape := mk 418622279 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s101 : Shape := mk 436754938 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s102 : Shape := mk 442928057 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s103 : Shape := mk 461840496 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s104 : Shape := mk 494699149 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s105 : Shape := mk 515237580 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s106 : Shape := mk 536408990 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s107 : Shape := mk 543609010 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s108 : Shape := mk 565644440 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s109 : Shape := mk 588343089 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s110 : Shape := mk 603850478 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s111 : Shape := mk 611718133 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s112 : Shape := mk 660550758 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s113 : Shape := mk 703429984 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s114 : Shape := mk 712250315 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s115 : Shape := mk 730139562 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s116 : Shape := mk 757602647 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s117 : Shape := mk 785833279 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s118 : Shape := mk 795416501 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s119 : Shape := mk 854769496 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s120 : Shape := mk 875272801 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s121 : Shape := mk 906716613 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s122 : Shape := mk 949950439 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s123 : Shape := mk 1006145595 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s124 : Shape := mk 1052867449 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s125 : Shape := mk 1113536148 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s126 : Shape := mk 1163928766 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s127 : Shape := mk 1202831123 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s128 : Shape := mk 1242700611 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s129 : Shape := mk 1269825410 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s130 : Shape := mk 1325404700 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s131 : Shape := mk 1368271485 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def s132 : Shape := mk 1397421386 (List.replicate 5 0 ++ [390994984] ++ List.replicate 47 0 ++ [196224994] ++ List.replicate 16 0)
def steps : List Shape := [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132]
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
def ds1 : List ℕ := [10, 61, 119, 348, 543, 1166]
def xs1 : List Shape := [s1,s2,s3,s4,s5,s6]
private theorem cc1 : compatible 69 base 1 ds1 xs1=true := by decide +kernel
private theorem ss1 : validChain [(390994984,0)] xs1=true := by decide +kernel
def ds2 : List ℕ := [2947, 3848, 7809, 11774, 14245, 20332]
def xs2 : List Shape := [s7,s8,s9,s10,s11,s12]
private theorem cc2 : compatible 69 base 7 ds2 xs2=true := by decide +kernel
private theorem ss2 : validChain s6 xs2=true := by decide +kernel
def ds3 : List ℕ := [32877, 50489, 57691, 83963, 105882, 118326]
def xs3 : List Shape := [s13,s14,s15,s16,s17,s18]
private theorem cc3 : compatible 69 base 13 ds3 xs3=true := by decide +kernel
private theorem ss3 : validChain s12 xs3=true := by decide +kernel
def ds4 : List ℕ := [162292, 197743, 261426, 368872, 433585, 468962]
def xs4 : List Shape := [s19,s20,s21,s22,s23,s24]
private theorem cc4 : compatible 69 base 19 ds4 xs4=true := by decide +kernel
private theorem ss4 : validChain s18 xs4=true := by decide +kernel
def ds5 : List ℕ := [546165, 588159, 679364, 1083936, 1227083, 1467814]
def xs5 : List Shape := [s25,s26,s27,s28,s29,s30]
private theorem cc5 : compatible 69 base 25 ds5 xs5=true := by decide +kernel
private theorem ss5 : validChain s24 xs5=true := by decide +kernel
def ds6 : List ℕ := [1555421, 2053685, 2166190, 2531555, 2941299, 3240818]
def xs6 : List Shape := [s31,s32,s33,s34,s35,s36]
private theorem cc6 : compatible 69 base 31 ds6 xs6=true := by decide +kernel
private theorem ss6 : validChain s30 xs6=true := by decide +kernel
def ds7 : List ℕ := [3732271, 4277607, 4472013, 5545264, 5781200, 6275577]
def xs7 : List Shape := [s37,s38,s39,s40,s41,s42]
private theorem cc7 : compatible 69 base 37 ds7 xs7=true := by decide +kernel
private theorem ss7 : validChain s36 xs7=true := by decide +kernel
def ds8 : List ℕ := [6534330, 8258831, 10304056, 11063491, 11458577, 12280398]
def xs8 : List Shape := [s43,s44,s45,s46,s47,s48]
private theorem cc8 : compatible 69 base 43 ds8 xs8=true := by decide +kernel
private theorem ss8 : validChain s42 xs8=true := by decide +kernel
def ds9 : List ℕ := [13595036, 14055844, 16538025, 18176960, 19934794, 21817143]
def xs9 : List Shape := [s49,s50,s51,s52,s53,s54]
private theorem cc9 : compatible 69 base 49 ds9 xs9=true := by decide +kernel
private theorem ss9 : validChain s48 xs9=true := by decide +kernel
def ds10 : List ℕ := [22473252, 24530581, 25978498, 26726033, 30708545, 37011975]
def xs10 : List Shape := [s55,s56,s57,s58,s59,s60]
private theorem cc10 : compatible 69 base 55 ds10 xs10=true := by decide +kernel
private theorem ss10 : validChain s54 xs10=true := by decide +kernel
def ds11 : List ℕ := [38978966, 39991354, 42075163, 50015053, 53741324, 60409697]
def xs11 : List Shape := [s61,s62,s63,s64,s65,s66]
private theorem cc11 : compatible 69 base 61 ds11 xs11=true := by decide +kernel
private theorem ss11 : validChain s60 xs11=true := by decide +kernel
def ds12 : List ℕ := [61814515, 64697512, 69209634, 75588028, 80653661, 85969737]
def xs12 : List Shape := [s67,s68,s69,s70,s71,s72]
private theorem cc12 : compatible 69 base 67 ds12 xs12=true := by decide +kernel
private theorem ss12 : validChain s66 xs12=true := by decide +kernel
def ds13 : List ℕ := [89656928, 95408521, 103502487, 107737340, 116595554, 128423603]
def xs13 : List Shape := [s73,s74,s75,s76,s77,s78]
private theorem cc13 : compatible 69 base 70 ds13 xs13=true := by decide +kernel
private theorem ss13 : validChain s72 xs13=true := by decide +kernel
def ds14 : List ℕ := [130893217, 143779788, 146467188, 154755766, 160473625, 169345680]
def xs14 : List Shape := [s79,s80,s81,s82,s83,s84]
private theorem cc14 : compatible 69 base 70 ds14 xs14=true := by decide +kernel
private theorem ss14 : validChain s78 xs14=true := by decide +kernel
def ds15 : List ℕ := [181741270, 188188231, 191475284, 198178383, 219346552, 234371394]
def xs15 : List Shape := [s85,s86,s87,s88,s89,s90]
private theorem cc15 : compatible 69 base 70 ds15 xs15=true := by decide +kernel
private theorem ss15 : validChain s84 xs15=true := by decide +kernel
def ds16 : List ℕ := [242166869, 258339575, 266723142, 279679019, 307000902, 311742141]
def xs16 : List Shape := [s91,s92,s93,s94,s95,s96]
private theorem cc16 : compatible 69 base 70 ds16 xs16=true := by decide +kernel
private theorem ss16 : validChain s90 xs16=true := by decide +kernel
def ds17 : List ℕ := [356925699, 373025107, 401060175, 418622279, 436754938, 442928057]
def xs17 : List Shape := [s97,s98,s99,s100,s101,s102]
private theorem cc17 : compatible 69 base 70 ds17 xs17=true := by decide +kernel
private theorem ss17 : validChain s96 xs17=true := by decide +kernel
def ds18 : List ℕ := [461840496, 494699149, 515237580, 536408990, 543609010, 565644440]
def xs18 : List Shape := [s103,s104,s105,s106,s107,s108]
private theorem cc18 : compatible 69 base 70 ds18 xs18=true := by decide +kernel
private theorem ss18 : validChain s102 xs18=true := by decide +kernel
def ds19 : List ℕ := [588343089, 603850478, 611718133, 660550758, 703429984, 712250315]
def xs19 : List Shape := [s109,s110,s111,s112,s113,s114]
private theorem cc19 : compatible 69 base 70 ds19 xs19=true := by decide +kernel
private theorem ss19 : validChain s108 xs19=true := by decide +kernel
def ds20 : List ℕ := [730139562, 757602647, 785833279, 795416501, 854769496, 875272801]
def xs20 : List Shape := [s115,s116,s117,s118,s119,s120]
private theorem cc20 : compatible 69 base 70 ds20 xs20=true := by decide +kernel
private theorem ss20 : validChain s114 xs20=true := by decide +kernel
def ds21 : List ℕ := [906716613, 949950439, 1006145595, 1052867449, 1113536148, 1163928766]
def xs21 : List Shape := [s121,s122,s123,s124,s125,s126]
private theorem cc21 : compatible 69 base 70 ds21 xs21=true := by decide +kernel
private theorem ss21 : validChain s120 xs21=true := by decide +kernel
def ds22 : List ℕ := [1202831123, 1242700611, 1269825410, 1325404700, 1368271485, 1397421386]
def xs22 : List Shape := [s127,s128,s129,s130,s131,s132]
private theorem cc22 : compatible 69 base 70 ds22 xs22=true := by decide +kernel
private theorem ss22 : validChain s126 xs22=true := by decide +kernel
private def dd23 : List ℕ := []
private def xx23 : List Shape := []
private theorem both23 : compatible 69 base 70 dd23 xx23=true ∧ validChain s132 xx23=true := ⟨rfl,rfl⟩
private def dd22 := ds22++dd23
private def xx22 := xs22++xx23
private theorem both22 : compatible 69 base 70 dd22 xx22=true ∧ validChain s126 xx22=true :=
  linkRules 69 base ds22 dd23 xs22 xx23 s126 cc22 ss22 both23
private def dd21 := ds21++dd22
private def xx21 := xs21++xx22
private theorem both21 : compatible 69 base 70 dd21 xx21=true ∧ validChain s120 xx21=true :=
  linkRules 69 base ds21 dd22 xs21 xx22 s120 cc21 ss21 both22
private def dd20 := ds20++dd21
private def xx20 := xs20++xx21
private theorem both20 : compatible 69 base 70 dd20 xx20=true ∧ validChain s114 xx20=true :=
  linkRules 69 base ds20 dd21 xs20 xx21 s114 cc20 ss20 both21
private def dd19 := ds19++dd20
private def xx19 := xs19++xx20
private theorem both19 : compatible 69 base 70 dd19 xx19=true ∧ validChain s108 xx19=true :=
  linkRules 69 base ds19 dd20 xs19 xx20 s108 cc19 ss19 both20
private def dd18 := ds18++dd19
private def xx18 := xs18++xx19
private theorem both18 : compatible 69 base 70 dd18 xx18=true ∧ validChain s102 xx18=true :=
  linkRules 69 base ds18 dd19 xs18 xx19 s102 cc18 ss18 both19
private def dd17 := ds17++dd18
private def xx17 := xs17++xx18
private theorem both17 : compatible 69 base 70 dd17 xx17=true ∧ validChain s96 xx17=true :=
  linkRules 69 base ds17 dd18 xs17 xx18 s96 cc17 ss17 both18
private def dd16 := ds16++dd17
private def xx16 := xs16++xx17
private theorem both16 : compatible 69 base 70 dd16 xx16=true ∧ validChain s90 xx16=true :=
  linkRules 69 base ds16 dd17 xs16 xx17 s90 cc16 ss16 both17
private def dd15 := ds15++dd16
private def xx15 := xs15++xx16
private theorem both15 : compatible 69 base 70 dd15 xx15=true ∧ validChain s84 xx15=true :=
  linkRules 69 base ds15 dd16 xs15 xx16 s84 cc15 ss15 both16
private def dd14 := ds14++dd15
private def xx14 := xs14++xx15
private theorem both14 : compatible 69 base 70 dd14 xx14=true ∧ validChain s78 xx14=true :=
  linkRules 69 base ds14 dd15 xs14 xx15 s78 cc14 ss14 both15
private def dd13 := ds13++dd14
private def xx13 := xs13++xx14
private theorem both13 : compatible 69 base 70 dd13 xx13=true ∧ validChain s72 xx13=true :=
  linkRules 69 base ds13 dd14 xs13 xx14 s72 cc13 ss13 both14
private def dd12 := ds12++dd13
private def xx12 := xs12++xx13
private theorem both12 : compatible 69 base 67 dd12 xx12=true ∧ validChain s66 xx12=true :=
  linkRules 69 base ds12 dd13 xs12 xx13 s66 cc12 ss12 both13
private def dd11 := ds11++dd12
private def xx11 := xs11++xx12
private theorem both11 : compatible 69 base 61 dd11 xx11=true ∧ validChain s60 xx11=true :=
  linkRules 69 base ds11 dd12 xs11 xx12 s60 cc11 ss11 both12
private def dd10 := ds10++dd11
private def xx10 := xs10++xx11
private theorem both10 : compatible 69 base 55 dd10 xx10=true ∧ validChain s54 xx10=true :=
  linkRules 69 base ds10 dd11 xs10 xx11 s54 cc10 ss10 both11
private def dd9 := ds9++dd10
private def xx9 := xs9++xx10
private theorem both9 : compatible 69 base 49 dd9 xx9=true ∧ validChain s48 xx9=true :=
  linkRules 69 base ds9 dd10 xs9 xx10 s48 cc9 ss9 both10
private def dd8 := ds8++dd9
private def xx8 := xs8++xx9
private theorem both8 : compatible 69 base 43 dd8 xx8=true ∧ validChain s42 xx8=true :=
  linkRules 69 base ds8 dd9 xs8 xx9 s42 cc8 ss8 both9
private def dd7 := ds7++dd8
private def xx7 := xs7++xx8
private theorem both7 : compatible 69 base 37 dd7 xx7=true ∧ validChain s36 xx7=true :=
  linkRules 69 base ds7 dd8 xs7 xx8 s36 cc7 ss7 both8
private def dd6 := ds6++dd7
private def xx6 := xs6++xx7
private theorem both6 : compatible 69 base 31 dd6 xx6=true ∧ validChain s30 xx6=true :=
  linkRules 69 base ds6 dd7 xs6 xx7 s30 cc6 ss6 both7
private def dd5 := ds5++dd6
private def xx5 := xs5++xx6
private theorem both5 : compatible 69 base 25 dd5 xx5=true ∧ validChain s24 xx5=true :=
  linkRules 69 base ds5 dd6 xs5 xx6 s24 cc5 ss5 both6
private def dd4 := ds4++dd5
private def xx4 := xs4++xx5
private theorem both4 : compatible 69 base 19 dd4 xx4=true ∧ validChain s18 xx4=true :=
  linkRules 69 base ds4 dd5 xs4 xx5 s18 cc4 ss4 both5
private def dd3 := ds3++dd4
private def xx3 := xs3++xx4
private theorem both3 : compatible 69 base 13 dd3 xx3=true ∧ validChain s12 xx3=true :=
  linkRules 69 base ds3 dd4 xs3 xx4 s12 cc3 ss3 both4
private def dd2 := ds2++dd3
private def xx2 := xs2++xx3
private theorem both2 : compatible 69 base 7 dd2 xx2=true ∧ validChain s6 xx2=true :=
  linkRules 69 base ds2 dd3 xs2 xx3 s6 cc2 ss2 both3
private def dd1 := ds1++dd2
private def xx1 := xs1++xx2
private theorem both1 : compatible 69 base 1 dd1 xx1=true ∧ validChain [(390994984,0)] xx1=true :=
  linkRules 69 base ds1 dd2 xs1 xx2 [(390994984,0)] cc1 ss1 both2
theorem compatible_data : compatible 69 base 1 inputs steps=true := both1.1
theorem safe_data : validChain [(390994984,0)] steps=true := both1.2
end R150
