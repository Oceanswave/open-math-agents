import PrimeComp43750x128
import PrimeComp43878x128
import PrimeComp44006x128
import PrimeComp44134x128
import PrimeComp44262x128
import PrimeComp44390x128
import PrimeComp44518x128
import PrimeComp44646x128
import PrimeComp44774x128
import PrimeComp44902x128
import PrimeComp45030x128
import PrimeComp45158x128
import PrimeComp45286x128
import PrimeComp45414x128
import PrimeComp45542x128
import PrimeComp45670x128
import PrimeComp45798x128
import PrimeComp45926x128
import PrimeComp46054x128
import PrimeComp46182x128
import PrimeComp46310x128
import PrimeComp46438x128
import PrimeComp46566x128
import PrimeComp46694x128
import PrimeComp46822x128
import PrimeComp46950x128
import PrimeComp47078x128
import PrimeComp47206x128
import PrimeComp47334x128
import PrimeComp47462x128
import PrimeComp47590x128
import PrimeComp47718x128
import PrimeComp47846x128
import PrimeComp47974x128
import PrimeComp48102x128
import PrimeComp48230x128
import PrimeComp48358x128
import PrimeComp48486x128
import PrimeComp48614x128
import PrimeComp48742x128
import PrimeComp48870x128
import PrimeComp48998x128
import PrimeComp49126x128
import PrimeComp49254x128
import PrimeComp49382x128
import PrimeComp49510x128
import PrimeComp49638x128
import PrimeComp49766x128
import PrimeComp49894x128
import PrimeComp50022x128
import PrimeComp50150x128
import PrimeComp50278x128
import PrimeComp50406x128
import PrimeComp50534x128
import PrimeComp50662x128
import PrimeComp50790x128
import PrimeComp50918x128
import PrimeComp51046x128
import PrimeComp51174x128
import PrimeComp51302x128
import PrimeComp51430x128
import PrimeComp51558x128
import PrimeComp51686x128
import PrimeComp51814x128
import PrimeComp51942x128
import PrimeComp52070x128
import PrimeComp52198x128
import PrimeComp52326x128
import PrimeComp52454x128
import PrimeComp52582x128
import PrimeComp52710x128
import PrimeComp52838x128
import PrimeComp52966x128
import PrimeComp53094x128
import PrimeComp53222x128
import PrimeComp53350x128
import PrimeComp53478x128
import PrimeComp53606x128
import PrimeComp53734x128
import PrimeComp53862x128
import PrimeComp53990x128
import PrimeComp54118x128
import PrimeComp54246x128
import PrimeComp54374x128
import PrimeComp54502x128
import PrimeComp54630x128
import PrimeComp54758x128
import PrimeComp54886x128
import PrimeComp55014x128
import PrimeComp55142x128
import PrimeComp55270x128
import PrimeComp55398x128
import PrimeComp55526x128
import PrimeComp55654x128
import PrimeComp55782x128
import PrimeComp55910x128
import PrimeComp56038x128
import PrimeComp56166x128
import PrimeComp56294x128
import PrimeComp56422x128
import PrimeComp56550x128
import PrimeComp56678x128
import PrimeComp56806x128
import PrimeComp56934x128
import PrimeComp57062x128
import PrimeComp57190x128
import PrimeComp57318x128
import PrimeComp57446x128
import PrimeComp57574x128
import PrimeComp57702x128
import PrimeComp57830x128
import PrimeComp57958x128
import PrimeComp58086x128
import PrimeComp58214x128
import PrimeComp58342x128
import PrimeComp58470x128
import PrimeComp58598x128
import PrimeComp58726x128
import PrimeComp58854x128
import PrimeComp58982x128
import PrimeComp59110x128
import PrimeComp59238x128
import PrimeComp59366x128
import PrimeComp59494x128
import PrimeComp59622x128
import PrimeComp59750x128
import PrimeComp59878x128
import PrimeComp60006x128
import PrimeComp60134x128
import PrimeComp60262x128
import PrimeComp60390x128
import PrimeComp60518x128
import PrimeComp60646x128
import PrimeComp60774x128
import PrimeComp60902x128
import PrimeComp61030x128
import PrimeComp61158x128
import PrimeComp61286x128
import PrimeComp61414x128
import PrimeComp61542x128
import PrimeComp61670x128
import PrimeComp61798x128
import PrimeComp61926x128
import PrimeComp62054x128
import PrimeComp62182x128
import PrimeComp62310x128
import PrimeComp62438x62
namespace PowerfulEuclid.PrimeFactorBound.ComplementSquare
private theorem part43750to44006 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<352049) : ExcludesThrough 8192 d := by
  by_cases lt : d<351025
  · exact primeComp43750 pr mod lo lt
  · exact primeComp43878 pr mod (by omega) hi
private theorem part44006to44262 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 352049≤d) (hi : d<354097) : ExcludesThrough 8192 d := by
  by_cases lt : d<353073
  · exact primeComp44006 pr mod lo lt
  · exact primeComp44134 pr mod (by omega) hi
private theorem part43750to44262 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<354097) : ExcludesThrough 8192 d := by
  by_cases lt : d<352049
  · exact part43750to44006 pr mod lo lt
  · exact part44006to44262 pr mod (by omega) hi
private theorem part44262to44518 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 354097≤d) (hi : d<356145) : ExcludesThrough 8192 d := by
  by_cases lt : d<355121
  · exact primeComp44262 pr mod lo lt
  · exact primeComp44390 pr mod (by omega) hi
private theorem part44646to44902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 357169≤d) (hi : d<359217) : ExcludesThrough 8192 d := by
  by_cases lt : d<358193
  · exact primeComp44646 pr mod lo lt
  · exact primeComp44774 pr mod (by omega) hi
private theorem part44518to44902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 356145≤d) (hi : d<359217) : ExcludesThrough 8192 d := by
  by_cases lt : d<357169
  · exact primeComp44518 pr mod lo lt
  · exact part44646to44902 pr mod (by omega) hi
private theorem part44262to44902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 354097≤d) (hi : d<359217) : ExcludesThrough 8192 d := by
  by_cases lt : d<356145
  · exact part44262to44518 pr mod lo lt
  · exact part44518to44902 pr mod (by omega) hi
private theorem part43750to44902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<359217) : ExcludesThrough 8192 d := by
  by_cases lt : d<354097
  · exact part43750to44262 pr mod lo lt
  · exact part44262to44902 pr mod (by omega) hi
private theorem part44902to45158 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 359217≤d) (hi : d<361265) : ExcludesThrough 8192 d := by
  by_cases lt : d<360241
  · exact primeComp44902 pr mod lo lt
  · exact primeComp45030 pr mod (by omega) hi
private theorem part45158to45414 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 361265≤d) (hi : d<363313) : ExcludesThrough 8192 d := by
  by_cases lt : d<362289
  · exact primeComp45158 pr mod lo lt
  · exact primeComp45286 pr mod (by omega) hi
private theorem part44902to45414 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 359217≤d) (hi : d<363313) : ExcludesThrough 8192 d := by
  by_cases lt : d<361265
  · exact part44902to45158 pr mod lo lt
  · exact part45158to45414 pr mod (by omega) hi
private theorem part45414to45670 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 363313≤d) (hi : d<365361) : ExcludesThrough 8192 d := by
  by_cases lt : d<364337
  · exact primeComp45414 pr mod lo lt
  · exact primeComp45542 pr mod (by omega) hi
private theorem part45798to46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 366385≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  by_cases lt : d<367409
  · exact primeComp45798 pr mod lo lt
  · exact primeComp45926 pr mod (by omega) hi
private theorem part45670to46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 365361≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  by_cases lt : d<366385
  · exact primeComp45670 pr mod lo lt
  · exact part45798to46054 pr mod (by omega) hi
private theorem part45414to46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 363313≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  by_cases lt : d<365361
  · exact part45414to45670 pr mod lo lt
  · exact part45670to46054 pr mod (by omega) hi
private theorem part44902to46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 359217≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  by_cases lt : d<363313
  · exact part44902to45414 pr mod lo lt
  · exact part45414to46054 pr mod (by omega) hi
private theorem part43750to46054 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<368433) : ExcludesThrough 8192 d := by
  by_cases lt : d<359217
  · exact part43750to44902 pr mod lo lt
  · exact part44902to46054 pr mod (by omega) hi
private theorem part46054to46310 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 368433≤d) (hi : d<370481) : ExcludesThrough 8192 d := by
  by_cases lt : d<369457
  · exact primeComp46054 pr mod lo lt
  · exact primeComp46182 pr mod (by omega) hi
private theorem part46310to46566 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 370481≤d) (hi : d<372529) : ExcludesThrough 8192 d := by
  by_cases lt : d<371505
  · exact primeComp46310 pr mod lo lt
  · exact primeComp46438 pr mod (by omega) hi
private theorem part46054to46566 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 368433≤d) (hi : d<372529) : ExcludesThrough 8192 d := by
  by_cases lt : d<370481
  · exact part46054to46310 pr mod lo lt
  · exact part46310to46566 pr mod (by omega) hi
private theorem part46566to46822 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 372529≤d) (hi : d<374577) : ExcludesThrough 8192 d := by
  by_cases lt : d<373553
  · exact primeComp46566 pr mod lo lt
  · exact primeComp46694 pr mod (by omega) hi
private theorem part46950to47206 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 375601≤d) (hi : d<377649) : ExcludesThrough 8192 d := by
  by_cases lt : d<376625
  · exact primeComp46950 pr mod lo lt
  · exact primeComp47078 pr mod (by omega) hi
private theorem part46822to47206 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 374577≤d) (hi : d<377649) : ExcludesThrough 8192 d := by
  by_cases lt : d<375601
  · exact primeComp46822 pr mod lo lt
  · exact part46950to47206 pr mod (by omega) hi
private theorem part46566to47206 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 372529≤d) (hi : d<377649) : ExcludesThrough 8192 d := by
  by_cases lt : d<374577
  · exact part46566to46822 pr mod lo lt
  · exact part46822to47206 pr mod (by omega) hi
private theorem part46054to47206 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 368433≤d) (hi : d<377649) : ExcludesThrough 8192 d := by
  by_cases lt : d<372529
  · exact part46054to46566 pr mod lo lt
  · exact part46566to47206 pr mod (by omega) hi
private theorem part47206to47462 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 377649≤d) (hi : d<379697) : ExcludesThrough 8192 d := by
  by_cases lt : d<378673
  · exact primeComp47206 pr mod lo lt
  · exact primeComp47334 pr mod (by omega) hi
private theorem part47462to47718 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 379697≤d) (hi : d<381745) : ExcludesThrough 8192 d := by
  by_cases lt : d<380721
  · exact primeComp47462 pr mod lo lt
  · exact primeComp47590 pr mod (by omega) hi
private theorem part47206to47718 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 377649≤d) (hi : d<381745) : ExcludesThrough 8192 d := by
  by_cases lt : d<379697
  · exact part47206to47462 pr mod lo lt
  · exact part47462to47718 pr mod (by omega) hi
private theorem part47718to47974 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 381745≤d) (hi : d<383793) : ExcludesThrough 8192 d := by
  by_cases lt : d<382769
  · exact primeComp47718 pr mod lo lt
  · exact primeComp47846 pr mod (by omega) hi
private theorem part48102to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 384817≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<385841
  · exact primeComp48102 pr mod lo lt
  · exact primeComp48230 pr mod (by omega) hi
private theorem part47974to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 383793≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<384817
  · exact primeComp47974 pr mod lo lt
  · exact part48102to48358 pr mod (by omega) hi
private theorem part47718to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 381745≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<383793
  · exact part47718to47974 pr mod lo lt
  · exact part47974to48358 pr mod (by omega) hi
private theorem part47206to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 377649≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<381745
  · exact part47206to47718 pr mod lo lt
  · exact part47718to48358 pr mod (by omega) hi
private theorem part46054to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 368433≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<377649
  · exact part46054to47206 pr mod lo lt
  · exact part47206to48358 pr mod (by omega) hi
private theorem part43750to48358 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<386865) : ExcludesThrough 8192 d := by
  by_cases lt : d<368433
  · exact part43750to46054 pr mod lo lt
  · exact part46054to48358 pr mod (by omega) hi
private theorem part48358to48614 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<388913) : ExcludesThrough 8192 d := by
  by_cases lt : d<387889
  · exact primeComp48358 pr mod lo lt
  · exact primeComp48486 pr mod (by omega) hi
private theorem part48614to48870 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 388913≤d) (hi : d<390961) : ExcludesThrough 8192 d := by
  by_cases lt : d<389937
  · exact primeComp48614 pr mod lo lt
  · exact primeComp48742 pr mod (by omega) hi
private theorem part48358to48870 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<390961) : ExcludesThrough 8192 d := by
  by_cases lt : d<388913
  · exact part48358to48614 pr mod lo lt
  · exact part48614to48870 pr mod (by omega) hi
private theorem part48870to49126 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 390961≤d) (hi : d<393009) : ExcludesThrough 8192 d := by
  by_cases lt : d<391985
  · exact primeComp48870 pr mod lo lt
  · exact primeComp48998 pr mod (by omega) hi
private theorem part49254to49510 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 394033≤d) (hi : d<396081) : ExcludesThrough 8192 d := by
  by_cases lt : d<395057
  · exact primeComp49254 pr mod lo lt
  · exact primeComp49382 pr mod (by omega) hi
private theorem part49126to49510 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 393009≤d) (hi : d<396081) : ExcludesThrough 8192 d := by
  by_cases lt : d<394033
  · exact primeComp49126 pr mod lo lt
  · exact part49254to49510 pr mod (by omega) hi
private theorem part48870to49510 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 390961≤d) (hi : d<396081) : ExcludesThrough 8192 d := by
  by_cases lt : d<393009
  · exact part48870to49126 pr mod lo lt
  · exact part49126to49510 pr mod (by omega) hi
private theorem part48358to49510 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<396081) : ExcludesThrough 8192 d := by
  by_cases lt : d<390961
  · exact part48358to48870 pr mod lo lt
  · exact part48870to49510 pr mod (by omega) hi
private theorem part49510to49766 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 396081≤d) (hi : d<398129) : ExcludesThrough 8192 d := by
  by_cases lt : d<397105
  · exact primeComp49510 pr mod lo lt
  · exact primeComp49638 pr mod (by omega) hi
private theorem part49766to50022 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 398129≤d) (hi : d<400177) : ExcludesThrough 8192 d := by
  by_cases lt : d<399153
  · exact primeComp49766 pr mod lo lt
  · exact primeComp49894 pr mod (by omega) hi
private theorem part49510to50022 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 396081≤d) (hi : d<400177) : ExcludesThrough 8192 d := by
  by_cases lt : d<398129
  · exact part49510to49766 pr mod lo lt
  · exact part49766to50022 pr mod (by omega) hi
private theorem part50022to50278 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 400177≤d) (hi : d<402225) : ExcludesThrough 8192 d := by
  by_cases lt : d<401201
  · exact primeComp50022 pr mod lo lt
  · exact primeComp50150 pr mod (by omega) hi
private theorem part50406to50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 403249≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  by_cases lt : d<404273
  · exact primeComp50406 pr mod lo lt
  · exact primeComp50534 pr mod (by omega) hi
private theorem part50278to50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 402225≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  by_cases lt : d<403249
  · exact primeComp50278 pr mod lo lt
  · exact part50406to50662 pr mod (by omega) hi
private theorem part50022to50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 400177≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  by_cases lt : d<402225
  · exact part50022to50278 pr mod lo lt
  · exact part50278to50662 pr mod (by omega) hi
private theorem part49510to50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 396081≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  by_cases lt : d<400177
  · exact part49510to50022 pr mod lo lt
  · exact part50022to50662 pr mod (by omega) hi
private theorem part48358to50662 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<405297) : ExcludesThrough 8192 d := by
  by_cases lt : d<396081
  · exact part48358to49510 pr mod lo lt
  · exact part49510to50662 pr mod (by omega) hi
private theorem part50662to50918 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 405297≤d) (hi : d<407345) : ExcludesThrough 8192 d := by
  by_cases lt : d<406321
  · exact primeComp50662 pr mod lo lt
  · exact primeComp50790 pr mod (by omega) hi
private theorem part50918to51174 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 407345≤d) (hi : d<409393) : ExcludesThrough 8192 d := by
  by_cases lt : d<408369
  · exact primeComp50918 pr mod lo lt
  · exact primeComp51046 pr mod (by omega) hi
private theorem part50662to51174 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 405297≤d) (hi : d<409393) : ExcludesThrough 8192 d := by
  by_cases lt : d<407345
  · exact part50662to50918 pr mod lo lt
  · exact part50918to51174 pr mod (by omega) hi
private theorem part51174to51430 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 409393≤d) (hi : d<411441) : ExcludesThrough 8192 d := by
  by_cases lt : d<410417
  · exact primeComp51174 pr mod lo lt
  · exact primeComp51302 pr mod (by omega) hi
private theorem part51558to51814 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 412465≤d) (hi : d<414513) : ExcludesThrough 8192 d := by
  by_cases lt : d<413489
  · exact primeComp51558 pr mod lo lt
  · exact primeComp51686 pr mod (by omega) hi
private theorem part51430to51814 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 411441≤d) (hi : d<414513) : ExcludesThrough 8192 d := by
  by_cases lt : d<412465
  · exact primeComp51430 pr mod lo lt
  · exact part51558to51814 pr mod (by omega) hi
private theorem part51174to51814 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 409393≤d) (hi : d<414513) : ExcludesThrough 8192 d := by
  by_cases lt : d<411441
  · exact part51174to51430 pr mod lo lt
  · exact part51430to51814 pr mod (by omega) hi
private theorem part50662to51814 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 405297≤d) (hi : d<414513) : ExcludesThrough 8192 d := by
  by_cases lt : d<409393
  · exact part50662to51174 pr mod lo lt
  · exact part51174to51814 pr mod (by omega) hi
private theorem part51814to52070 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 414513≤d) (hi : d<416561) : ExcludesThrough 8192 d := by
  by_cases lt : d<415537
  · exact primeComp51814 pr mod lo lt
  · exact primeComp51942 pr mod (by omega) hi
private theorem part52198to52454 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 417585≤d) (hi : d<419633) : ExcludesThrough 8192 d := by
  by_cases lt : d<418609
  · exact primeComp52198 pr mod lo lt
  · exact primeComp52326 pr mod (by omega) hi
private theorem part52070to52454 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 416561≤d) (hi : d<419633) : ExcludesThrough 8192 d := by
  by_cases lt : d<417585
  · exact primeComp52070 pr mod lo lt
  · exact part52198to52454 pr mod (by omega) hi
private theorem part51814to52454 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 414513≤d) (hi : d<419633) : ExcludesThrough 8192 d := by
  by_cases lt : d<416561
  · exact part51814to52070 pr mod lo lt
  · exact part52070to52454 pr mod (by omega) hi
private theorem part52454to52710 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 419633≤d) (hi : d<421681) : ExcludesThrough 8192 d := by
  by_cases lt : d<420657
  · exact primeComp52454 pr mod lo lt
  · exact primeComp52582 pr mod (by omega) hi
private theorem part52838to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 422705≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<423729
  · exact primeComp52838 pr mod lo lt
  · exact primeComp52966 pr mod (by omega) hi
private theorem part52710to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 421681≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<422705
  · exact primeComp52710 pr mod lo lt
  · exact part52838to53094 pr mod (by omega) hi
private theorem part52454to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 419633≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<421681
  · exact part52454to52710 pr mod lo lt
  · exact part52710to53094 pr mod (by omega) hi
private theorem part51814to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 414513≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<419633
  · exact part51814to52454 pr mod lo lt
  · exact part52454to53094 pr mod (by omega) hi
private theorem part50662to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 405297≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<414513
  · exact part50662to51814 pr mod lo lt
  · exact part51814to53094 pr mod (by omega) hi
private theorem part48358to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 386865≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<405297
  · exact part48358to50662 pr mod lo lt
  · exact part50662to53094 pr mod (by omega) hi
private theorem part43750to53094 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<424753) : ExcludesThrough 8192 d := by
  by_cases lt : d<386865
  · exact part43750to48358 pr mod lo lt
  · exact part48358to53094 pr mod (by omega) hi
private theorem part53094to53350 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<426801) : ExcludesThrough 8192 d := by
  by_cases lt : d<425777
  · exact primeComp53094 pr mod lo lt
  · exact primeComp53222 pr mod (by omega) hi
private theorem part53350to53606 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 426801≤d) (hi : d<428849) : ExcludesThrough 8192 d := by
  by_cases lt : d<427825
  · exact primeComp53350 pr mod lo lt
  · exact primeComp53478 pr mod (by omega) hi
private theorem part53094to53606 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<428849) : ExcludesThrough 8192 d := by
  by_cases lt : d<426801
  · exact part53094to53350 pr mod lo lt
  · exact part53350to53606 pr mod (by omega) hi
private theorem part53606to53862 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 428849≤d) (hi : d<430897) : ExcludesThrough 8192 d := by
  by_cases lt : d<429873
  · exact primeComp53606 pr mod lo lt
  · exact primeComp53734 pr mod (by omega) hi
private theorem part53990to54246 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 431921≤d) (hi : d<433969) : ExcludesThrough 8192 d := by
  by_cases lt : d<432945
  · exact primeComp53990 pr mod lo lt
  · exact primeComp54118 pr mod (by omega) hi
private theorem part53862to54246 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 430897≤d) (hi : d<433969) : ExcludesThrough 8192 d := by
  by_cases lt : d<431921
  · exact primeComp53862 pr mod lo lt
  · exact part53990to54246 pr mod (by omega) hi
private theorem part53606to54246 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 428849≤d) (hi : d<433969) : ExcludesThrough 8192 d := by
  by_cases lt : d<430897
  · exact part53606to53862 pr mod lo lt
  · exact part53862to54246 pr mod (by omega) hi
private theorem part53094to54246 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<433969) : ExcludesThrough 8192 d := by
  by_cases lt : d<428849
  · exact part53094to53606 pr mod lo lt
  · exact part53606to54246 pr mod (by omega) hi
private theorem part54246to54502 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 433969≤d) (hi : d<436017) : ExcludesThrough 8192 d := by
  by_cases lt : d<434993
  · exact primeComp54246 pr mod lo lt
  · exact primeComp54374 pr mod (by omega) hi
private theorem part54502to54758 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 436017≤d) (hi : d<438065) : ExcludesThrough 8192 d := by
  by_cases lt : d<437041
  · exact primeComp54502 pr mod lo lt
  · exact primeComp54630 pr mod (by omega) hi
private theorem part54246to54758 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 433969≤d) (hi : d<438065) : ExcludesThrough 8192 d := by
  by_cases lt : d<436017
  · exact part54246to54502 pr mod lo lt
  · exact part54502to54758 pr mod (by omega) hi
private theorem part54758to55014 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 438065≤d) (hi : d<440113) : ExcludesThrough 8192 d := by
  by_cases lt : d<439089
  · exact primeComp54758 pr mod lo lt
  · exact primeComp54886 pr mod (by omega) hi
private theorem part55142to55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 441137≤d) (hi : d<443185) : ExcludesThrough 8192 d := by
  by_cases lt : d<442161
  · exact primeComp55142 pr mod lo lt
  · exact primeComp55270 pr mod (by omega) hi
private theorem part55014to55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 440113≤d) (hi : d<443185) : ExcludesThrough 8192 d := by
  by_cases lt : d<441137
  · exact primeComp55014 pr mod lo lt
  · exact part55142to55398 pr mod (by omega) hi
private theorem part54758to55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 438065≤d) (hi : d<443185) : ExcludesThrough 8192 d := by
  by_cases lt : d<440113
  · exact part54758to55014 pr mod lo lt
  · exact part55014to55398 pr mod (by omega) hi
private theorem part54246to55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 433969≤d) (hi : d<443185) : ExcludesThrough 8192 d := by
  by_cases lt : d<438065
  · exact part54246to54758 pr mod lo lt
  · exact part54758to55398 pr mod (by omega) hi
private theorem part53094to55398 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<443185) : ExcludesThrough 8192 d := by
  by_cases lt : d<433969
  · exact part53094to54246 pr mod lo lt
  · exact part54246to55398 pr mod (by omega) hi
private theorem part55398to55654 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 443185≤d) (hi : d<445233) : ExcludesThrough 8192 d := by
  by_cases lt : d<444209
  · exact primeComp55398 pr mod lo lt
  · exact primeComp55526 pr mod (by omega) hi
private theorem part55654to55910 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 445233≤d) (hi : d<447281) : ExcludesThrough 8192 d := by
  by_cases lt : d<446257
  · exact primeComp55654 pr mod lo lt
  · exact primeComp55782 pr mod (by omega) hi
private theorem part55398to55910 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 443185≤d) (hi : d<447281) : ExcludesThrough 8192 d := by
  by_cases lt : d<445233
  · exact part55398to55654 pr mod lo lt
  · exact part55654to55910 pr mod (by omega) hi
private theorem part55910to56166 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 447281≤d) (hi : d<449329) : ExcludesThrough 8192 d := by
  by_cases lt : d<448305
  · exact primeComp55910 pr mod lo lt
  · exact primeComp56038 pr mod (by omega) hi
private theorem part56294to56550 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 450353≤d) (hi : d<452401) : ExcludesThrough 8192 d := by
  by_cases lt : d<451377
  · exact primeComp56294 pr mod lo lt
  · exact primeComp56422 pr mod (by omega) hi
private theorem part56166to56550 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 449329≤d) (hi : d<452401) : ExcludesThrough 8192 d := by
  by_cases lt : d<450353
  · exact primeComp56166 pr mod lo lt
  · exact part56294to56550 pr mod (by omega) hi
private theorem part55910to56550 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 447281≤d) (hi : d<452401) : ExcludesThrough 8192 d := by
  by_cases lt : d<449329
  · exact part55910to56166 pr mod lo lt
  · exact part56166to56550 pr mod (by omega) hi
private theorem part55398to56550 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 443185≤d) (hi : d<452401) : ExcludesThrough 8192 d := by
  by_cases lt : d<447281
  · exact part55398to55910 pr mod lo lt
  · exact part55910to56550 pr mod (by omega) hi
private theorem part56550to56806 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 452401≤d) (hi : d<454449) : ExcludesThrough 8192 d := by
  by_cases lt : d<453425
  · exact primeComp56550 pr mod lo lt
  · exact primeComp56678 pr mod (by omega) hi
private theorem part56934to57190 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 455473≤d) (hi : d<457521) : ExcludesThrough 8192 d := by
  by_cases lt : d<456497
  · exact primeComp56934 pr mod lo lt
  · exact primeComp57062 pr mod (by omega) hi
private theorem part56806to57190 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 454449≤d) (hi : d<457521) : ExcludesThrough 8192 d := by
  by_cases lt : d<455473
  · exact primeComp56806 pr mod lo lt
  · exact part56934to57190 pr mod (by omega) hi
private theorem part56550to57190 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 452401≤d) (hi : d<457521) : ExcludesThrough 8192 d := by
  by_cases lt : d<454449
  · exact part56550to56806 pr mod lo lt
  · exact part56806to57190 pr mod (by omega) hi
private theorem part57190to57446 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 457521≤d) (hi : d<459569) : ExcludesThrough 8192 d := by
  by_cases lt : d<458545
  · exact primeComp57190 pr mod lo lt
  · exact primeComp57318 pr mod (by omega) hi
private theorem part57574to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 460593≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<461617
  · exact primeComp57574 pr mod lo lt
  · exact primeComp57702 pr mod (by omega) hi
private theorem part57446to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 459569≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<460593
  · exact primeComp57446 pr mod lo lt
  · exact part57574to57830 pr mod (by omega) hi
private theorem part57190to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 457521≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<459569
  · exact part57190to57446 pr mod lo lt
  · exact part57446to57830 pr mod (by omega) hi
private theorem part56550to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 452401≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<457521
  · exact part56550to57190 pr mod lo lt
  · exact part57190to57830 pr mod (by omega) hi
private theorem part55398to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 443185≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<452401
  · exact part55398to56550 pr mod lo lt
  · exact part56550to57830 pr mod (by omega) hi
private theorem part53094to57830 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<462641) : ExcludesThrough 8192 d := by
  by_cases lt : d<443185
  · exact part53094to55398 pr mod lo lt
  · exact part55398to57830 pr mod (by omega) hi
private theorem part57830to58086 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<464689) : ExcludesThrough 8192 d := by
  by_cases lt : d<463665
  · exact primeComp57830 pr mod lo lt
  · exact primeComp57958 pr mod (by omega) hi
private theorem part58086to58342 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 464689≤d) (hi : d<466737) : ExcludesThrough 8192 d := by
  by_cases lt : d<465713
  · exact primeComp58086 pr mod lo lt
  · exact primeComp58214 pr mod (by omega) hi
private theorem part57830to58342 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<466737) : ExcludesThrough 8192 d := by
  by_cases lt : d<464689
  · exact part57830to58086 pr mod lo lt
  · exact part58086to58342 pr mod (by omega) hi
private theorem part58342to58598 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 466737≤d) (hi : d<468785) : ExcludesThrough 8192 d := by
  by_cases lt : d<467761
  · exact primeComp58342 pr mod lo lt
  · exact primeComp58470 pr mod (by omega) hi
private theorem part58726to58982 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 469809≤d) (hi : d<471857) : ExcludesThrough 8192 d := by
  by_cases lt : d<470833
  · exact primeComp58726 pr mod lo lt
  · exact primeComp58854 pr mod (by omega) hi
private theorem part58598to58982 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 468785≤d) (hi : d<471857) : ExcludesThrough 8192 d := by
  by_cases lt : d<469809
  · exact primeComp58598 pr mod lo lt
  · exact part58726to58982 pr mod (by omega) hi
private theorem part58342to58982 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 466737≤d) (hi : d<471857) : ExcludesThrough 8192 d := by
  by_cases lt : d<468785
  · exact part58342to58598 pr mod lo lt
  · exact part58598to58982 pr mod (by omega) hi
private theorem part57830to58982 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<471857) : ExcludesThrough 8192 d := by
  by_cases lt : d<466737
  · exact part57830to58342 pr mod lo lt
  · exact part58342to58982 pr mod (by omega) hi
private theorem part58982to59238 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 471857≤d) (hi : d<473905) : ExcludesThrough 8192 d := by
  by_cases lt : d<472881
  · exact primeComp58982 pr mod lo lt
  · exact primeComp59110 pr mod (by omega) hi
private theorem part59238to59494 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 473905≤d) (hi : d<475953) : ExcludesThrough 8192 d := by
  by_cases lt : d<474929
  · exact primeComp59238 pr mod lo lt
  · exact primeComp59366 pr mod (by omega) hi
private theorem part58982to59494 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 471857≤d) (hi : d<475953) : ExcludesThrough 8192 d := by
  by_cases lt : d<473905
  · exact part58982to59238 pr mod lo lt
  · exact part59238to59494 pr mod (by omega) hi
private theorem part59494to59750 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 475953≤d) (hi : d<478001) : ExcludesThrough 8192 d := by
  by_cases lt : d<476977
  · exact primeComp59494 pr mod lo lt
  · exact primeComp59622 pr mod (by omega) hi
private theorem part59878to60134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 479025≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  by_cases lt : d<480049
  · exact primeComp59878 pr mod lo lt
  · exact primeComp60006 pr mod (by omega) hi
private theorem part59750to60134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 478001≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  by_cases lt : d<479025
  · exact primeComp59750 pr mod lo lt
  · exact part59878to60134 pr mod (by omega) hi
private theorem part59494to60134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 475953≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  by_cases lt : d<478001
  · exact part59494to59750 pr mod lo lt
  · exact part59750to60134 pr mod (by omega) hi
private theorem part58982to60134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 471857≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  by_cases lt : d<475953
  · exact part58982to59494 pr mod lo lt
  · exact part59494to60134 pr mod (by omega) hi
private theorem part57830to60134 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<481073) : ExcludesThrough 8192 d := by
  by_cases lt : d<471857
  · exact part57830to58982 pr mod lo lt
  · exact part58982to60134 pr mod (by omega) hi
private theorem part60134to60390 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 481073≤d) (hi : d<483121) : ExcludesThrough 8192 d := by
  by_cases lt : d<482097
  · exact primeComp60134 pr mod lo lt
  · exact primeComp60262 pr mod (by omega) hi
private theorem part60390to60646 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 483121≤d) (hi : d<485169) : ExcludesThrough 8192 d := by
  by_cases lt : d<484145
  · exact primeComp60390 pr mod lo lt
  · exact primeComp60518 pr mod (by omega) hi
private theorem part60134to60646 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 481073≤d) (hi : d<485169) : ExcludesThrough 8192 d := by
  by_cases lt : d<483121
  · exact part60134to60390 pr mod lo lt
  · exact part60390to60646 pr mod (by omega) hi
private theorem part60646to60902 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 485169≤d) (hi : d<487217) : ExcludesThrough 8192 d := by
  by_cases lt : d<486193
  · exact primeComp60646 pr mod lo lt
  · exact primeComp60774 pr mod (by omega) hi
private theorem part61030to61286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 488241≤d) (hi : d<490289) : ExcludesThrough 8192 d := by
  by_cases lt : d<489265
  · exact primeComp61030 pr mod lo lt
  · exact primeComp61158 pr mod (by omega) hi
private theorem part60902to61286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 487217≤d) (hi : d<490289) : ExcludesThrough 8192 d := by
  by_cases lt : d<488241
  · exact primeComp60902 pr mod lo lt
  · exact part61030to61286 pr mod (by omega) hi
private theorem part60646to61286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 485169≤d) (hi : d<490289) : ExcludesThrough 8192 d := by
  by_cases lt : d<487217
  · exact part60646to60902 pr mod lo lt
  · exact part60902to61286 pr mod (by omega) hi
private theorem part60134to61286 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 481073≤d) (hi : d<490289) : ExcludesThrough 8192 d := by
  by_cases lt : d<485169
  · exact part60134to60646 pr mod lo lt
  · exact part60646to61286 pr mod (by omega) hi
private theorem part61286to61542 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 490289≤d) (hi : d<492337) : ExcludesThrough 8192 d := by
  by_cases lt : d<491313
  · exact primeComp61286 pr mod lo lt
  · exact primeComp61414 pr mod (by omega) hi
private theorem part61670to61926 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 493361≤d) (hi : d<495409) : ExcludesThrough 8192 d := by
  by_cases lt : d<494385
  · exact primeComp61670 pr mod lo lt
  · exact primeComp61798 pr mod (by omega) hi
private theorem part61542to61926 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 492337≤d) (hi : d<495409) : ExcludesThrough 8192 d := by
  by_cases lt : d<493361
  · exact primeComp61542 pr mod lo lt
  · exact part61670to61926 pr mod (by omega) hi
private theorem part61286to61926 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 490289≤d) (hi : d<495409) : ExcludesThrough 8192 d := by
  by_cases lt : d<492337
  · exact part61286to61542 pr mod lo lt
  · exact part61542to61926 pr mod (by omega) hi
private theorem part61926to62182 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 495409≤d) (hi : d<497457) : ExcludesThrough 8192 d := by
  by_cases lt : d<496433
  · exact primeComp61926 pr mod lo lt
  · exact primeComp62054 pr mod (by omega) hi
private theorem part62310to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 498481≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<499505
  · exact primeComp62310 pr mod lo lt
  · exact primeComp62438 pr mod (by omega) hi
private theorem part62182to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 497457≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<498481
  · exact primeComp62182 pr mod lo lt
  · exact part62310to62500 pr mod (by omega) hi
private theorem part61926to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 495409≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<497457
  · exact part61926to62182 pr mod lo lt
  · exact part62182to62500 pr mod (by omega) hi
private theorem part61286to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 490289≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<495409
  · exact part61286to61926 pr mod lo lt
  · exact part61926to62500 pr mod (by omega) hi
private theorem part60134to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 481073≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<490289
  · exact part60134to61286 pr mod lo lt
  · exact part61286to62500 pr mod (by omega) hi
private theorem part57830to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 462641≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<481073
  · exact part57830to60134 pr mod lo lt
  · exact part60134to62500 pr mod (by omega) hi
private theorem part53094to62500 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 424753≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<462641
  · exact part53094to57830 pr mod lo lt
  · exact part57830to62500 pr mod (by omega) hi
theorem factors350001to500001 {d : ℕ} (pr : d.Prime) (mod : d%8=1) (lo : 350001≤d) (hi : d<500001) : ExcludesThrough 8192 d := by
  by_cases lt : d<424753
  · exact part43750to53094 pr mod lo lt
  · exact part53094to62500 pr mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.ComplementSquare
