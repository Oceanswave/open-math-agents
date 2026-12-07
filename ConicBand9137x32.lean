import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve146273a0 : Chart := ⟨146273,48111401,28546796,17616696185385,6400315031552,80765088410151509,7042112877772,2558467287577,36026,1163103158106790871029,-30659,-989829004729809063312,177237,11,11⟩
private def box146273a0 := curve146273a0.asBox
private theorem pass146273a0 : window curve146273a0 box146273a0 qs29 0 12=true := by decide +kernel
private theorem no146273a0 {u v:ℤ} : ¬ Parameters curve146273a0 u v := by
  apply misses (b:=box146273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146273a0
private def shape146273o0 : Shape 146273:=primeShape curve146273a0 (by
  constructor
  · change Nat.Prime 146273;norm_num
  · decide +kernel) no146273a0
theorem viaConic146273 : PowerfulEuclid.Cube.Primitive.SquareGoal 146273:=squareGoal (by decide +kernel) (clearNorm 146273 146273 (by norm_num) (by decide) (by decide) [shape146273o0] (by decide +kernel))
private def shape146353o0 : Shape 146353:=badShape 146353 17 36588799 42379524 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve146353a0 : Chart := ⟨146353,40672484,38477439,5700214690125524697314830951365568949179449711,2257861804808744069905607409718614316745943818,11125220617026148494608458779656083989673629243152,-1261667054651516045746658495011164607223759522,-499747817923060309409266298714292829439518045,-366173673741726248661,901673485036015036675652544220751233784174955416531166996623391924929,-140079217039802093128,344933906686262948559434621030898391810869518231099633957057824756133,177164,18,14⟩
private def box146353a0 := curve146353a0.asBox
private theorem pass146353a0 : window curve146353a0 box146353a0 qs29 0 15=true := by decide +kernel
private theorem no146353a0 {u v:ℤ} : ¬ Parameters curve146353a0 u v := by
  apply misses (b:=box146353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146353a0
private def curve146353a1 : Chart := ⟨146353,40672484,38477439,1791882173679375679985716308979718652573173394548533729907690718,709766655839346653232920085826167975061783981693769703623225939,3497251524610660112443156528253754605525932271618647163303277278464,97240467095783397825207287169682717123815645885400231377732727,38517064434605907903783412353069832756146838123248637925153253,-142810612954643852369620076177,-27103472650689882260703810903834165883394698006620138760898339369032199544390441014483392918590,-193991653864436297962993261082,-36816924010029431432580442541757908287246438717657993102364600264936002212096341135974424301053,177164,21,12⟩
private def box146353a1 := curve146353a1.asBox
private theorem pass146353a1 : window curve146353a1 box146353a1 qs29 0 13=true := by decide +kernel
private theorem no146353a1 {u v:ℤ} : ¬ Parameters curve146353a1 u v := by
  apply misses (b:=box146353a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146353a1
private def shape146353o1 : Shape 146353:=doubleShape curve146353a0 curve146353a1 17 8609 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no146353a0 no146353a1
theorem viaConic146353 : PowerfulEuclid.Cube.Primitive.SquareGoal 146353:=squareGoal (by decide +kernel) (clearNorm 146353 17 (by norm_num) (by decide) (by decide) [shape146353o0,shape146353o1] (by decide +kernel))
private def curve146369a0 : Chart := ⟨146369,54011540,14783303,120184711134948,10020330831995,859728133572231110,-27223556140907,-2269748259818,-68270,13294948915096605009661,-95599,18617018036243157204022,177150,12,5⟩
private def box146369a0 := curve146369a0.asBox
private theorem pass146369a0 : window curve146369a0 box146369a0 qs29 0 6=true := by decide +kernel
private theorem no146369a0 {u v:ℤ} : ¬ Parameters curve146369a0 u v := by
  apply misses (b:=box146369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146369a0
private def shape146369o0 : Shape 146369:=primeShape curve146369a0 (by
  constructor
  · change Nat.Prime 146369;norm_num
  · decide +kernel) no146369a0
theorem viaConic146369 : PowerfulEuclid.Cube.Primitive.SquareGoal 146369:=squareGoal (by decide +kernel) (clearNorm 146369 146369 (by norm_num) (by decide) (by decide) [shape146369o0] (by decide +kernel))
private def shape146401o0 : Shape 146401:=badShape 146401 281 31623524 46236375 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve146401a0 : Chart := ⟨146401,37121724,41950295,96266943690366562307087075771319077940241860181,29584244965520059387174045178268255439745904180,269409532240530068005279359123011512379228963822358,-21733043033367495912452399763585920375837092777,-6678883158619210903137790958794721440002936839,-429431564411527382393,26118623013487856818322718181041051698833785324443922745820451906500786,-3133804731457541085690,190602347759388223235607504490732103348947944082007133483000734892376637,177121,19,8⟩
private def box146401a0 := curve146401a0.asBox
private theorem pass146401a0 : window curve146401a0 box146401a0 qs29 0 9=true := by decide +kernel
private theorem no146401a0 {u v:ℤ} : ¬ Parameters curve146401a0 u v := by
  apply misses (b:=box146401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146401a0
private def curve146401a1 : Chart := ⟨146401,37121724,41950295,116439130197599646563881666265143715685674101337908831657362745150135654061,35783454000758826777835360165854543123651718279083482376807020701403977860,325862756191029660741905818184639985637608905161226822388037650632251072851198,-47788848499735555122223561694566215136614232380751173083735028967269242367,-14686214669737989958380372534912793053192393369032184438322439548097575879,58544538524158107408641597986761671,-7829764991756139370405747512986689333330114918207398417828970378803121358204794101709954766166240644345041852230,-18961960142099841915549286412752660,2535978512059227707127190173129799958158417587174501338214592750190097012455292797953567137786974880160408420031,177121,16,10⟩
private def box146401a1 := curve146401a1.asBox
private theorem pass146401a1 : window curve146401a1 box146401a1 qs29 0 11=true := by decide +kernel
private theorem no146401a1 {u v:ℤ} : ¬ Parameters curve146401a1 u v := by
  apply misses (b:=box146401a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146401a1
private def shape146401o1 : Shape 146401:=doubleShape curve146401a0 curve146401a1 281 521 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no146401a0 no146401a1
theorem viaConic146401 : PowerfulEuclid.Cube.Primitive.SquareGoal 146401:=squareGoal (by decide +kernel) (clearNorm 146401 281 (by norm_num) (by decide) (by decide) [shape146401o0,shape146401o1] (by decide +kernel))
private def curve146417a0 : Chart := ⟨146417,29755177,47471128,2884502575151761,104791447089,15733560952539633076,-612558374344106,-22253708153,205593,-686929078952521301911744,-9697,32399698815633796212119,177106,24,3⟩
private def box146417a0 := curve146417a0.asBox
private theorem pass146417a0 : window curve146417a0 box146417a0 qs29 0 4=true := by decide +kernel
private theorem no146417a0 {u v:ℤ} : ¬ Parameters curve146417a0 u v := by
  apply misses (b:=box146417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146417a0
private def shape146417o0 : Shape 146417:=primeShape curve146417a0 (by
  constructor
  · change Nat.Prime 146417;norm_num
  · decide +kernel) no146417a0
theorem viaConic146417 : PowerfulEuclid.Cube.Primitive.SquareGoal 146417:=squareGoal (by decide +kernel) (clearNorm 146417 146417 (by norm_num) (by decide) (by decide) [shape146417o0] (by decide +kernel))
private def curve146449a0 : Chart := ⟨146449,41500935,37664432,3764189912853761408708299,94620950329012923952485,23681858621195481807847841640,-1412752894356582356304306,-35512560348672484394891,18660080353,-165853244876863330134558147564374619740,-3765053409,33464289177991304781077036887075494203,177077,9,8⟩
private def box146449a0 := curve146449a0.asBox
private theorem pass146449a0 : window curve146449a0 box146449a0 qs29 0 9=true := by decide +kernel
private theorem no146449a0 {u v:ℤ} : ¬ Parameters curve146449a0 u v := by
  apply misses (b:=box146449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146449a0
private def shape146449o0 : Shape 146449:=primeShape curve146449a0 (by
  constructor
  · change Nat.Prime 146449;norm_num
  · decide +kernel) no146449a0
theorem viaConic146449 : PowerfulEuclid.Cube.Primitive.SquareGoal 146449:=squareGoal (by decide +kernel) (clearNorm 146449 146449 (by norm_num) (by decide) (by decide) [shape146449o0] (by decide +kernel))
private def curve146513a0 : Chart := ⟨146513,52084604,20790641,1256150378387,2711714500,9057758653127074,45065119926,97284323,9775,3176408929853621738,-1677,-544945040958007535,177019,10,6⟩
private def box146513a0 := curve146513a0.asBox
private theorem pass146513a0 : window curve146513a0 box146513a0 qs29 0 7=true := by decide +kernel
private theorem no146513a0 {u v:ℤ} : ¬ Parameters curve146513a0 u v := by
  apply misses (b:=box146513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146513a0
private def shape146513o0 : Shape 146513:=primeShape curve146513a0 (by
  constructor
  · change Nat.Prime 146513;norm_num
  · decide +kernel) no146513a0
theorem viaConic146513 : PowerfulEuclid.Cube.Primitive.SquareGoal 146513:=squareGoal (by decide +kernel) (clearNorm 146513 146513 (by norm_num) (by decide) (by decide) [shape146513o0] (by decide +kernel))
private def curve146561a0 : Chart := ⟨146561,27016985,49175516,879786445849130261972651379980199296523260849,111040924338819205596351682300944863709498820,3312180494292829202716239680995529290767561810685,-182736250439851107044345362423524420841870301,-23063781278724827269906159758737231165066531,6327710341198458671,-4353194064398407586337723616658962356356070817362970984968866111433,-2968138322273880918853,2041952211799396444731818657095903841383268403712874317792218014442388,176976,144,0⟩
private def box146561a0 := curve146561a0.asBox
private theorem pass146561a0 : window curve146561a0 box146561a0 qs29 0 1=true := by decide +kernel
private theorem no146561a0 {u v:ℤ} : ¬ Parameters curve146561a0 u v := by
  apply misses (b:=box146561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146561a0
private def curve146561a1 : Chart := ⟨146561,27016985,49175516,126956617001097977106805956888088821411705775212436355051918245213233,16023638655998153964106627860988363884792336684624557015113632027740,477960569222672636648491830360474062243834551168052794707484017831601885,-9760367617854140516656530742058579809752926206907608600101658322927,-1231890133437059342868157123467352641739828197214576846851477486163,-30435144273328007447974783167345,1118351355745409073026132484055531713352277229786270508540359156214353835997767622344590699015541955981,-83572801955463593572169469898954,3070915502518012368072882385676490044627112631674632126087604896904679868204854667579531171134519039475,176976,32,3⟩
private def box146561a1 := curve146561a1.asBox
private theorem pass146561a1 : window curve146561a1 box146561a1 qs29 0 4=true := by decide +kernel
private theorem no146561a1 {u v:ℤ} : ¬ Parameters curve146561a1 u v := by
  apply misses (b:=box146561a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146561a1
private def shape146561o0 : Shape 146561:=doubleShape curve146561a0 curve146561a1 113 1297 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no146561a0 no146561a1
private def shape146561o1 : Shape 146561:=badShape 146561 113 34798759 44013580 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic146561 : PowerfulEuclid.Cube.Primitive.SquareGoal 146561:=squareGoal (by decide +kernel) (clearNorm 146561 113 (by norm_num) (by decide) (by decide) [shape146561o0,shape146561o1] (by decide +kernel))
private def curve146609a0 : Chart := ⟨146609,52353740,20256577,32326371,8860,233875501810,-6235414,-1709,-60,2706726180139,19,-857129957044,176932,8,7⟩
private def box146609a0 := curve146609a0.asBox
private theorem pass146609a0 : window curve146609a0 box146609a0 qs29 0 8=true := by decide +kernel
private theorem no146609a0 {u v:ℤ} : ¬ Parameters curve146609a0 u v := by
  apply misses (b:=box146609a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146609a0
private def shape146609o0 : Shape 146609:=primeShape curve146609a0 (by
  constructor
  · change Nat.Prime 146609;norm_num
  · decide +kernel) no146609a0
theorem viaConic146609 : PowerfulEuclid.Cube.Primitive.SquareGoal 146609:=squareGoal (by decide +kernel) (clearNorm 146609 146609 (by norm_num) (by decide) (by decide) [shape146609o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,5,3,23,0,3,5,7,3,0,0,3,0,0,3,0,5,3,13,0,3,5,0,3,47,0,3,11,7,3,383]
private def accepted : List ℕ:=[146273,146353,146369,146401,146417,146449,146513,146561,146609]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9137+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9137 {b : ℕ} (lo : 146193≤b) (hi : b<146705) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9137,by omega⟩
  have eq : 16*(9137+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic146273
  · exact viaConic146353
  · exact viaConic146369
  · exact viaConic146401
  · exact viaConic146417
  · exact viaConic146449
  · exact viaConic146513
  · exact viaConic146561
  · exact viaConic146609
#print axioms conicRange9137
end PrimeQuartic191889.AllSmall
