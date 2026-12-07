import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve73553a0 : Chart := ⟨73553,19094096,5774119,305392096682703440333,852151901290567736,1333333768459956081854672,61538787579124608092,171714970388221861,1933459,519475401473711449086311076293,-543709750,-146082146384496016494198182487189,296809,27,6⟩
private def box73553a0 := curve73553a0.asBox
private theorem pass73553a0 : window curve73553a0 box73553a0 qs29 0 7=true := by decide +kernel
private theorem no73553a0 {u v:ℤ} : ¬ Parameters curve73553a0 u v := by
  apply misses (b:=box73553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73553a0
private def shape73553o0 : Shape 73553:=primeShape curve73553a0 (by
  constructor
  · change Nat.Prime 73553;norm_num
  · decide +kernel) no73553a0
theorem viaConic73553 : PowerfulEuclid.Cube.Primitive.SquareGoal 73553:=squareGoal (by decide +kernel) (clearNorm 73553 73553 (by norm_num) (by decide) (by decide) [shape73553o0] (by decide +kernel))
private def curve73681a0 : Chart := ⟨73681,19067121,6037460,1208600041,61056,5277378194175,536383571,27097,78,182686175320187,-1649,-3862173116704979,296422,64,2⟩
private def box73681a0 := curve73681a0.asBox
private theorem pass73681a0 : window curve73681a0 box73681a0 qs29 0 3=true := by decide +kernel
private theorem no73681a0 {u v:ℤ} : ¬ Parameters curve73681a0 u v := by
  apply misses (b:=box73681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73681a0
private def shape73681o0 : Shape 73681:=primeShape curve73681a0 (by
  constructor
  · change Nat.Prime 73681;norm_num
  · decide +kernel) no73681a0
theorem viaConic73681 : PowerfulEuclid.Cube.Primitive.SquareGoal 73681:=squareGoal (by decide +kernel) (clearNorm 73681 73681 (by norm_num) (by decide) (by decide) [shape73681o0] (by decide +kernel))
private def curve73729a0 : Chart := ⟨73729,19897217,2211120,15919811174156052709602784471377294725034387104811,6330798303729365615257571546123774292223973931904,61640909546440838416330333149552087206718528925101205,-7174511378837921082981349933706555425265250962989,-2853073065399721117799890798987043764578960107005,29674974759748047032227,-824354120480956740891889127031670278026035997612998356429307562974406522629,-693020497654168591038,19251719923748559275583944555859706562344854726728547514689159692887281863,296278,27,7⟩
private def box73729a0 := curve73729a0.asBox
private theorem pass73729a0 : window curve73729a0 box73729a0 qs29 0 8=true := by decide +kernel
private theorem no73729a0 {u v:ℤ} : ¬ Parameters curve73729a0 u v := by
  apply misses (b:=box73729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73729a0
private def curve73729a1 : Chart := ⟨73729,19897217,2211120,51171018619774871965205168410916993347590898669213325657408063283,20349072866581902310092677343290751026044080577258934013990415904,198132257747831355357084139895499046922387098913689830722576711389069,20463991569744222947370137277611240207691569352097685478643163542,8137873093519337510574832280835059395428369143561388800568707643,-956184035869619914082467172194,-75764011796042421105100204340651024976083727682028516219511431279801979799570322651785564511503517,4825865354392276716588366725279,382381326105034242863190594035264515179972020716681974076562635285089106506033297888659168636521826,296278,42,5⟩
private def box73729a1 := curve73729a1.asBox
private theorem pass73729a1 : window curve73729a1 box73729a1 qs29 0 6=true := by decide +kernel
private theorem no73729a1 {u v:ℤ} : ¬ Parameters curve73729a1 u v := by
  apply misses (b:=box73729a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73729a1
private def shape73729o0 : Shape 73729:=doubleShape curve73729a0 curve73729a1 17 4337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no73729a0 no73729a1
private def curve73729a2 : Chart := ⟨73729,19573192,4204575,3084587106161922958858339354883909705526909293,1265898160371714040075477363139887420713782868,11046754486815230262723317734279212089935331047900,-1476480656798019599974563787205526008405252068,-605939817206419174207388345401126727628701611,149691160946325720749,-791519432071041820114579017665607838100497546723825259150366114542832,1030466780605383065424,-5448781850555004342394740046146874026905952637101862411586142591314981,296278,24,10⟩
private def box73729a2 := curve73729a2.asBox
private theorem pass73729a2 : window curve73729a2 box73729a2 qs29 0 11=true := by decide +kernel
private theorem no73729a2 {u v:ℤ} : ¬ Parameters curve73729a2 u v := by
  apply misses (b:=box73729a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73729a2
private def curve73729a3 : Chart := ⟨73729,19573192,4204575,5696267783572742894865240573206195443740056752123653275253304093,2337718034264072313042374635611366173095986507137746355540312724,20399901036022550443880476833504226437325009860939173445095989772996,-1600785169337329920938196495777348850889983076219336971303438210,-656953728568430513977305732123013974847367888450267712660834323,469682131170647980034359721103,-2692618052600022872521775049999843642309244963790237716380642094074340353059123215488345858914918,969553893106077942486484447705,-5558308784367068383116382536876641035861335491821499764105134737654760431273663609220136108825497,296278,17,13⟩
private def box73729a3 := curve73729a3.asBox
private theorem pass73729a3 : window curve73729a3 box73729a3 qs29 0 14=true := by decide +kernel
private theorem no73729a3 {u v:ℤ} : ¬ Parameters curve73729a3 u v := by
  apply misses (b:=box73729a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73729a3
private def shape73729o1 : Shape 73729:=doubleShape curve73729a2 curve73729a3 17 4337 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no73729a2 no73729a3
theorem viaConic73729 : PowerfulEuclid.Cube.Primitive.SquareGoal 73729:=squareGoal (by decide +kernel) (clearNorm 73729 17 (by norm_num) (by decide) (by decide) [shape73729o0,shape73729o1] (by decide +kernel))
private def curve73841a0 : Chart := ⟨73841,19577311,4398460,3196963158968887978548461675707297589752,2293082043471331688149415022710056945545,5714901858605648432882736001134650734715737,948607538431042396179147287468228946343,680406624823083652693829282920265944468,-307599925542913937,-521607638579473941603928665624305392179939666856060843969360,-567424568825458070,-962201108776703952282208635224360256253745877286089349519727,295941,31,18⟩
private def box73841a0 := curve73841a0.asBox
private theorem pass73841a0 : window curve73841a0 box73841a0 qs29 0 19=true := by decide +kernel
private theorem no73841a0 {u v:ℤ} : ¬ Parameters curve73841a0 u v := by
  apply misses (b:=box73841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73841a0
private def curve73841a1 : Chart := ⟨73841,19577311,4398460,184122224379224812939736028464652597795505703739724498590452,132065133544961811330079360364610471360138902060972412547605,329137493927038315680312918378126236799753048516416695378365587,-63631941771499805803981172828967362852076305844523456324249,-45641208800899976307905618584536494014168817884363309041247,2857785899156123694012407902,-325069340638553900737283445288275195495602667356229567653902935524575299561649098778923625,1004837752173610322050803015,-114298956280894352536816346181474443118990495989751004020685580808682578735653655073493537,295941,31,19⟩
private def box73841a1 := curve73841a1.asBox
private theorem pass73841a1 : window curve73841a1 box73841a1 qs29 0 20=true := by decide +kernel
private theorem no73841a1 {u v:ℤ} : ¬ Parameters curve73841a1 u v := by
  apply misses (b:=box73841a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73841a1
private def shape73841o0 : Shape 73841:=doubleShape curve73841a0 curve73841a1 41 1801 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no73841a0 no73841a1
private def shape73841o1 : Shape 73841:=badShape 73841 41 12708020 15528161 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic73841 : PowerfulEuclid.Cube.Primitive.SquareGoal 73841:=squareGoal (by decide +kernel) (clearNorm 73841 41 (by norm_num) (by decide) (by decide) [shape73841o0,shape73841o1] (by decide +kernel))
private def ws : Array ℕ:=#[13,5,3,151,0,3,5,11,3,7,47,3,0,13,3,0,5,3,11,109,3,5,0,3,31,37,3,29,107,3,7,5]
private def accepted : List ℕ:=[73553,73681,73729,73841]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4593+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4593 {b : ℕ} (lo : 73489≤b) (hi : b<74001) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4593,by omega⟩
  have eq : 16*(4593+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic73553
  · exact viaConic73681
  · exact viaConic73729
  · exact viaConic73841
#print axioms conicRange4593
end PrimeQuartic191889.AllSmall
