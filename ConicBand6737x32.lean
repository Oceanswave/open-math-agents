import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve107857a0 : Chart := ⟨107857,35291412,3038257,164500886858617,138716106282,977172139502505492,-47307007800137,-39891845249,118839,-33395450057752630314731,-73076,20535395858433100353245,222736,9,9⟩
private def box107857a0 := curve107857a0.asBox
private theorem pass107857a0 : window curve107857a0 box107857a0 qs29 0 10=true := by decide +kernel
private theorem no107857a0 {u v:ℤ} : ¬ Parameters curve107857a0 u v := by
  apply misses (b:=box107857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107857a0
private def shape107857o0 : Shape 107857:=primeShape curve107857a0 (by
  constructor
  · change Nat.Prime 107857;norm_num
  · decide +kernel) no107857a0
theorem viaConic107857 : PowerfulEuclid.Cube.Primitive.SquareGoal 107857:=squareGoal (by decide +kernel) (clearNorm 107857 107857 (by norm_num) (by decide) (by decide) [shape107857o0] (by decide +kernel))
private def curve107873a0 : Chart := ⟨107873,35003176,5481871,39082861,3597750,226873559614,4043706,372241,58,1361460679827,-57,-1337987219830,222712,12,7⟩
private def box107873a0 := curve107873a0.asBox
private theorem pass107873a0 : window curve107873a0 box107873a0 qs29 0 8=true := by decide +kernel
private theorem no107873a0 {u v:ℤ} : ¬ Parameters curve107873a0 u v := by
  apply misses (b:=box107873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107873a0
private def shape107873o0 : Shape 107873:=primeShape curve107873a0 (by
  constructor
  · change Nat.Prime 107873;norm_num
  · decide +kernel) no107873a0
theorem viaConic107873 : PowerfulEuclid.Cube.Primitive.SquareGoal 107873:=squareGoal (by decide +kernel) (clearNorm 107873 107873 (by norm_num) (by decide) (by decide) [shape107873o0] (by decide +kernel))
private def curve107953a0 : Chart := ⟨107953,10232416,33961239,2844501692687591874163100815423554689047,151730514569362645697914302488001765160,7296688489954306071723598354100643716871972,302295472365174553816117457232503720213,16124950001565721018461541247540773023,-95478436986475248,-74038319489308233667971926029215043549978520577582185096573,762706960107217915,591437641539275690854675518533450476030464480097029912150727,222588,25,8⟩
private def box107953a0 := curve107953a0.asBox
private theorem pass107953a0 : window curve107953a0 box107953a0 qs29 0 9=true := by decide +kernel
private theorem no107953a0 {u v:ℤ} : ¬ Parameters curve107953a0 u v := by
  apply misses (b:=box107953a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107953a0
private def curve107953a1 : Chart := ⟨107953,10232416,33961239,2320894371170607165006624560988666191296015545749130096006047,123800417522685757041652289390404297706240340683731319683240,5953536005289404245787823565252655997272382854116642766476179252,599398238148297475177780703165380286208667553552337084115364,31972912281955226139674232007668079197225122141501820547263,1726324805418906818855684483,2654346297735408459329471096910556803580879144093242018740745638868254739013722492062085681,20571682222518589948476484380,31630414145779097580412556646263867811317005538048201341503472379916954655564477386570395807,222588,23,9⟩
private def box107953a1 := curve107953a1.asBox
private theorem pass107953a1 : window curve107953a1 box107953a1 qs29 0 10=true := by decide +kernel
private theorem no107953a1 {u v:ℤ} : ¬ Parameters curve107953a1 u v := by
  apply misses (b:=box107953a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107953a1
private def shape107953o0 : Shape 107953:=doubleShape curve107953a0 curve107953a1 41 2633 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no107953a0 no107953a1
private def curve107953a2 : Chart := ⟨107953,28986569,20441304,5479951466709804957911836657322682592681,2292461530702116881069429890423492745648,14301624487874107355086623464189211614517477,1545900724031416031060172753124389462782,646706081551185689722653152389038072377,279282002898410910,1126764640081598976056003677637430552590023121915310253191113,-799973468885094313,-3227496968614264739807695556416902226678777418020469981720407,222588,30,8⟩
private def box107953a2 := curve107953a2.asBox
private theorem pass107953a2 : window curve107953a2 box107953a2 qs29 0 9=true := by decide +kernel
private theorem no107953a2 {u v:ℤ} : ¬ Parameters curve107953a2 u v := by
  apply misses (b:=box107953a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107953a2
private def curve107953a3 : Chart := ⟨107953,28986569,20441304,10694916987941494255689115820526542011198558919999439416240937,4474069874130186350417600028535986196872734951346283908027920,27911686375288587729625283053963049609929974212269424175066384229,-1189931497050220144520969071684867089460208538120443005157291,-497791303030555724703526871128401249498125811252734727793687,7446165483575458697084467133,-23124018206063484981370270521115243522518884279352755041738381438347499929067847431714310177,46855839551609108107575356965,-145510503257245867733221479354730467395043195052172998142989471536748098957383522503507736382,222588,49,5⟩
private def box107953a3 := curve107953a3.asBox
private theorem pass107953a3 : window curve107953a3 box107953a3 qs29 0 6=true := by decide +kernel
private theorem no107953a3 {u v:ℤ} : ¬ Parameters curve107953a3 u v := by
  apply misses (b:=box107953a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107953a3
private def shape107953o1 : Shape 107953:=doubleShape curve107953a2 curve107953a3 41 2633 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no107953a2 no107953a3
theorem viaConic107953 : PowerfulEuclid.Cube.Primitive.SquareGoal 107953:=squareGoal (by decide +kernel) (clearNorm 107953 41 (by norm_num) (by decide) (by decide) [shape107953o0,shape107953o1] (by decide +kernel))
private def shape108001o0 : Shape 108001:=badShape 108001 17 13936780 32642199 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve108001a0 : Chart := ⟨108001,31071924,17154665,3209567556399956007731178943,1633068738484468725309316902,7575313365094046988781400773140,445377633247099356722183216,226613796686011669506067231,-55654767079,-58503904853211990453761206135360598533582,1686793149822,1773145251046645673652951448444866749098195,222514,73,3⟩
private def box108001a0 := curve108001a0.asBox
private theorem pass108001a0 : window curve108001a0 box108001a0 qs29 0 4=true := by decide +kernel
private theorem no108001a0 {u v:ℤ} : ¬ Parameters curve108001a0 u v := by
  apply misses (b:=box108001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108001a0
private def curve108001a1 : Chart := ⟨108001,31071924,17154665,22391203819927305009353924655983121010943,11392638400955615443479294509832855656670,52852418350829371138196067192540606953368224,-9912613248384321867637919019667707799525,-5043534919139119751730032712475477838443,226988122092857305,-5311029511801855223270639496023997769777081192599506743130802,-3313898990907288482,77538045504597033793770307345639822860006579595201598613628333,222514,68,4⟩
private def box108001a1 := curve108001a1.asBox
private theorem pass108001a1 : window curve108001a1 box108001a1 qs29 0 5=true := by decide +kernel
private theorem no108001a1 {u v:ℤ} : ¬ Parameters curve108001a1 u v := by
  apply misses (b:=box108001a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108001a1
private def shape108001o1 : Shape 108001:=doubleShape curve108001a0 curve108001a1 17 6353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no108001a0 no108001a1
theorem viaConic108001 : PowerfulEuclid.Cube.Primitive.SquareGoal 108001:=squareGoal (by decide +kernel) (clearNorm 108001 17 (by norm_num) (by decide) (by decide) [shape108001o0,shape108001o1] (by decide +kernel))
private def curve108113a0 : Chart := ⟨108113,34767016,7411129,20070629013292750918371373771155515718793652,11047570032719371586575893529765454163918525,80469654929697979400413732396194522498324524708,6953827333773043886630890483595691204319387,3827627645073616080442690282473501010558988,-14455138799348470815,-403011393706738002509016032248966642983467744950937323089100740476,-64478209238465180576,-1797661947741363205187556609819512557622923463448425656617996240545,222341,39,4⟩
private def box108113a0 := curve108113a0.asBox
private theorem pass108113a0 : window curve108113a0 box108113a0 qs29 0 5=true := by decide +kernel
private theorem no108113a0 {u v:ℤ} : ¬ Parameters curve108113a0 u v := by
  apply misses (b:=box108113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108113a0
private def curve108113a1 : Chart := ⟨108113,34767016,7411129,27898626375815473242367086930898331339073763560644401678941221714,15356371168006785694147633605842108515059441937463941808188236885,111854632756532558548739390526475170389647608866324212759209568332746,10613388609288852969549517232554533779445804428587934061855792393,5841977043565859144303596958097659173433669484229591276433848679,-478827913997453924321706524905,-20375331441139347792314022128758182902832534445032384825897141020845447106062970114446572477176522,2723342492561650362623567845543,115885069127313340350598014514816176538838218125959213876380380009994739465061593475525584992876669,222341,21,8⟩
private def box108113a1 := curve108113a1.asBox
private theorem pass108113a1 : window curve108113a1 box108113a1 qs29 0 9=true := by decide +kernel
private theorem no108113a1 {u v:ℤ} : ¬ Parameters curve108113a1 u v := by
  apply misses (b:=box108113a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108113a1
private def shape108113o0 : Shape 108113:=doubleShape curve108113a0 curve108113a1 73 1481 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no108113a0 no108113a1
private def shape108113o1 : Shape 108113:=badShape 108113 73 24973639 25297976 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic108113 : PowerfulEuclid.Cube.Primitive.SquareGoal 108113:=squareGoal (by decide +kernel) (clearNorm 108113 73 (by norm_num) (by decide) (by decide) [shape108113o0,shape108113o1] (by decide +kernel))
private def curve108161a0 : Chart := ⟨108161,26336959,23910640,348148472035000,69977539565329,1377757412914490641,45775106736231,9200756573821,-33448,-6059095297047965425817,-194335,-35203727713221010554477,222267,13,12⟩
private def box108161a0 := curve108161a0.asBox
private theorem pass108161a0 : window curve108161a0 box108161a0 qs29 0 13=true := by decide +kernel
private theorem no108161a0 {u v:ℤ} : ¬ Parameters curve108161a0 u v := by
  apply misses (b:=box108161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108161a0
private def shape108161o0 : Shape 108161:=primeShape curve108161a0 (by
  constructor
  · change Nat.Prime 108161;norm_num
  · decide +kernel) no108161a0
theorem viaConic108161 : PowerfulEuclid.Cube.Primitive.SquareGoal 108161:=squareGoal (by decide +kernel) (clearNorm 108161 108161 (by norm_num) (by decide) (by decide) [shape108161o0] (by decide +kernel))
private def curve108193a0 : Chart := ⟨108193,33157504,12925071,171847872880255,39569885740224,866890404466490816,-6209407258904,-1429785144449,87614,-2744376478452917301669,179425,-5620217655242480503709,222217,14,9⟩
private def box108193a0 := curve108193a0.asBox
private theorem pass108193a0 : window curve108193a0 box108193a0 qs29 0 10=true := by decide +kernel
private theorem no108193a0 {u v:ℤ} : ¬ Parameters curve108193a0 u v := by
  apply misses (b:=box108193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108193a0
private def shape108193o0 : Shape 108193:=primeShape curve108193a0 (by
  constructor
  · change Nat.Prime 108193;norm_num
  · decide +kernel) no108193a0
theorem viaConic108193 : PowerfulEuclid.Cube.Primitive.SquareGoal 108193:=squareGoal (by decide +kernel) (clearNorm 108193 108193 (by norm_num) (by decide) (by decide) [shape108193o0] (by decide +kernel))
private def shape108209o0 : Shape 108209:=badShape 108209 241 7803952 34729495 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve108209a0 : Chart := ⟨108209,34672552,8053175,528768773543022418047315601469286452537110877595931,345723017995617127117871812385894058664246336373412,1614231381792021515722816419766307426405035196380185928,159917094481358973464669030009171781214435358275367,104558028574066947119523002177466194699535650586055,8921058345745655742749,4355231617590235777931151187763901659274131104372275301024354185894684835064,634187780949954503470482,309608408334176316699322114944343890822571688382022889269657423851296950636901,222193,46,5⟩
private def box108209a0 := curve108209a0.asBox
private theorem pass108209a0 : window curve108209a0 box108209a0 qs29 0 6=true := by decide +kernel
private theorem no108209a0 {u v:ℤ} : ¬ Parameters curve108209a0 u v := by
  apply misses (b:=box108209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108209a0
private def curve108209a1 : Chart := ⟨108209,34672552,8053175,1117870804588256011216612259135061408563512378310436558054861850969527634,730893516464424542951210709434422906629087501347007466623112794582089291,3412648824673151727969391111370706852480110443120332906746931087134047060570,111057649367741144759933796323267721872189869702979389749931603825344507,72612430294714720638136288584778762970085424471355585580598779176004157,-6763419085711380370620226975537303,-2293056532177260290738296083708150168754743077932495486282607631686813201130546081015140869172159945666149994,8874473489730989563320860854541526,3008784336350374505238348803967001219061587387522728426995638529940288033726125951665225437732882314024833181,222193,19,12⟩
private def box108209a1 := curve108209a1.asBox
private theorem pass108209a1 : window curve108209a1 box108209a1 qs29 0 13=true := by decide +kernel
private theorem no108209a1 {u v:ℤ} : ¬ Parameters curve108209a1 u v := by
  apply misses (b:=box108209a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108209a1
private def shape108209o1 : Shape 108209:=doubleShape curve108209a0 curve108209a1 241 449 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no108209a0 no108209a1
theorem viaConic108209 : PowerfulEuclid.Cube.Primitive.SquareGoal 108209:=squareGoal (by decide +kernel) (clearNorm 108209 241 (by norm_num) (by decide) (by decide) [shape108209o0,shape108209o1] (by decide +kernel))
private def curve108289a0 : Chart := ⟨108289,31576688,16515585,4717804931586,1287473792891,21209662304274730,374724139435,102261012501,19493,32838561726400862384,15164,25545783102608253075,222070,15,9⟩
private def box108289a0 := curve108289a0.asBox
private theorem pass108289a0 : window curve108289a0 box108289a0 qs29 0 10=true := by decide +kernel
private theorem no108289a0 {u v:ℤ} : ¬ Parameters curve108289a0 u v := by
  apply misses (b:=box108289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108289a0
private def shape108289o0 : Shape 108289:=primeShape curve108289a0 (by
  constructor
  · change Nat.Prime 108289;norm_num
  · decide +kernel) no108289a0
theorem viaConic108289 : PowerfulEuclid.Cube.Primitive.SquareGoal 108289:=squareGoal (by decide +kernel) (clearNorm 108289 108289 (by norm_num) (by decide) (by decide) [shape108289o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,13,5,3,0,0,3,5,11,3,0,101,3,0,7,3,167,5,3,11,0,3,5,0,3,0,0,3,7,29,3,0]
private def accepted : List ℕ:=[107857,107873,107953,108001,108113,108161,108193,108209,108289]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6737+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6737 {b : ℕ} (lo : 107793≤b) (hi : b<108305) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6737,by omega⟩
  have eq : 16*(6737+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic107857
  · exact viaConic107873
  · exact viaConic107953
  · exact viaConic108001
  · exact viaConic108113
  · exact viaConic108161
  · exact viaConic108193
  · exact viaConic108209
  · exact viaConic108289
#print axioms conicRange6737
end PrimeQuartic191889.AllSmall
