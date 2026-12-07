import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve127249a0 : Chart := ⟨127249,6524100,44920943,85926366049,34214400,218873286352050,-16234631918,-6464351,218,-9014990090596037,-2451,101356608770875627,196760,14,12⟩
private def box127249a0 := curve127249a0.asBox
private theorem pass127249a0 : window curve127249a0 box127249a0 qs29 0 13=true := by decide +kernel
private theorem no127249a0 {u v:ℤ} : ¬ Parameters curve127249a0 u v := by
  apply misses (b:=box127249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127249a0
private def shape127249o0 : Shape 127249:=primeShape curve127249a0 (by
  constructor
  · change Nat.Prime 127249;norm_num
  · decide +kernel) no127249a0
theorem viaConic127249 : PowerfulEuclid.Cube.Primitive.SquareGoal 127249:=squareGoal (by decide +kernel) (clearNorm 127249 127249 (by norm_num) (by decide) (by decide) [shape127249o0] (by decide +kernel))
private def curve127297a0 : Chart := ⟨127297,38930463,23392448,131243821,18385461,737919035028,62600862,8769523,44,15486840922395,151,53148022256401,196704,12,8⟩
private def box127297a0 := curve127297a0.asBox
private theorem pass127297a0 : window curve127297a0 box127297a0 qs29 0 9=true := by decide +kernel
private theorem no127297a0 {u v:ℤ} : ¬ Parameters curve127297a0 u v := by
  apply misses (b:=box127297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127297a0
private def shape127297o0 : Shape 127297:=primeShape curve127297a0 (by
  constructor
  · change Nat.Prime 127297;norm_num
  · decide +kernel) no127297a0
theorem viaConic127297 : PowerfulEuclid.Cube.Primitive.SquareGoal 127297:=squareGoal (by decide +kernel) (clearNorm 127297 127297 (by norm_num) (by decide) (by decide) [shape127297o0] (by decide +kernel))
private def curve127313a0 : Chart := ⟨127313,42858556,15056881,103839726725708685457078584714211910172226185499025,67223550995339478129535425596762108003305400124198,241338025371136523467175858138284863936142754037473776,11457672696882903308912477007692532192620635597863,7417444836515771581177354950840857142945299865755,-15665321044844950919761,-417155457930457825191128127642844439023403668600472469680163119967981271092,-144160589013226174002965,-3838885673212968453712350621192003109571069970885674880786873182958670381139,196686,41,6⟩
private def box127313a0 := curve127313a0.asBox
private theorem pass127313a0 : window curve127313a0 box127313a0 qs29 0 7=true := by decide +kernel
private theorem no127313a0 {u v:ℤ} : ¬ Parameters curve127313a0 u v := by
  apply misses (b:=box127313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127313a0
private def curve127313a1 : Chart := ⟨127313,42858556,15056881,153754586646270284474095008793228685753605583203014439977054063481616,99537331444261349672384305939888423979411511155409110051387401694895,357347130073505967023256273199250904448303444272632566346964842628471286,-73790846171734686763303427645786379740694808371245680861924527412271,-47770567845538999423645492805568516943730624848669466631195935157634,-51807059198153212877902629184794,8884922612507893794485253026688142744187038371706592868662574048722022119773222627180753204415161926209,91362783800340855478106182795285,-15668738513500785151498909407302743373819258300854665927069931145179438177270558387353059195626481500439,196686,17,17⟩
private def box127313a1 := curve127313a1.asBox
private theorem pass127313a1 : window curve127313a1 box127313a1 qs29 0 18=true := by decide +kernel
private theorem no127313a1 {u v:ℤ} : ¬ Parameters curve127313a1 u v := by
  apply misses (b:=box127313a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127313a1
private def shape127313o0 : Shape 127313:=doubleShape curve127313a0 curve127313a1 17 7489 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no127313a0 no127313a1
private def curve127313a2 : Chart := ⟨127313,41123441,19298396,5850812978262765938049920982214221608347967657734707,1306435365394365339986981482499602490636160824628680,32288188348921434402785923654867750508195146508217755717,2160433420235192371604707354759435653996754586957215,482405887055582133956895057458780111055584221193443,438356216242074409110583,5226314234530599149433255782050149512291037256840511180416280138644629743086038,655635399954871397509824,7816831372488287225262668347250258052622137229304559038749638487450132296962311,196686,16,6⟩
private def box127313a2 := curve127313a2.asBox
private theorem pass127313a2 : window curve127313a2 box127313a2 qs29 0 7=true := by decide +kernel
private theorem no127313a2 {u v:ℤ} : ¬ Parameters curve127313a2 u v := by
  apply misses (b:=box127313a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127313a2
private def curve127313a3 : Chart := ⟨127313,41123441,19298396,2456658386004130332525450215315086493717525014500219120715853904427219,548550330594005392976477222475207238435652034223726891952866384053080,13557269559783227878092161951131784705241730997786703969977043422650445669,515625898890802309566344042867586668518518103721034767227516805870319,115134753334363380534078827182178817918413528866725134174469010381459,-326450738587403581738265998843156,-928923266105263638040218236630209439678513760714884502440002172447935294842166229332710907285457271458221,301047611785552214049165744784943,856638070427129346252836150575371145799148274943826635956504176145580669167116572771574394903049927200509,196686,11,9⟩
private def box127313a3 := curve127313a3.asBox
private theorem pass127313a3 : window curve127313a3 box127313a3 qs29 0 10=true := by decide +kernel
private theorem no127313a3 {u v:ℤ} : ¬ Parameters curve127313a3 u v := by
  apply misses (b:=box127313a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127313a3
private def shape127313o1 : Shape 127313:=doubleShape curve127313a2 curve127313a3 17 7489 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no127313a2 no127313a3
theorem viaConic127313 : PowerfulEuclid.Cube.Primitive.SquareGoal 127313:=squareGoal (by decide +kernel) (clearNorm 127313 17 (by norm_num) (by decide) (by decide) [shape127313o0,shape127313o1] (by decide +kernel))
private def curve127537a0 : Chart := ⟨127537,39209687,23174928,48256062958766442182807101571134835666170612449,5262373837576407549957718045770466983452248081,280088516997141604552480432330232723481228062774296,3090588425964025748301046903033059905911778786,337031881142200984380047953393878415668643683,1257561447703006127546,22558686376459825908257485990809677936800919819921204484534327068093043,-1887830048246156403833,-33864719746481667419213256046248116779435469907130288785138107850578833,196427,13,7⟩
private def box127537a0 := curve127537a0.asBox
private theorem pass127537a0 : window curve127537a0 box127537a0 qs29 0 8=true := by decide +kernel
private theorem no127537a0 {u v:ℤ} : ¬ Parameters curve127537a0 u v := by
  apply misses (b:=box127537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127537a0
private def curve127537a1 : Chart := ⟨127537,39209687,23174928,113830582956247460406086761170468572772131360170355440455491708284543,12413343421257808471467411589985614806028978784289261653131486395793,660697065079230493720368446180219855564036854196377851972077241326322984,23721344497752193583830655788323188439700267925598287477716015988643,2586837280607997989618416991896688961661226493873132974881677712300,4806067910680038866483313717067,661717501812887410835718928600559633026388214256989818002764932025421260693173039113655546864434602551,-133639370188136137289685399196098,-18399971000873437681057209223875469491504630340425359838639281471098202748504874490920409585603743938791,196427,10,8⟩
private def box127537a1 := curve127537a1.asBox
private theorem pass127537a1 : window curve127537a1 box127537a1 qs29 0 9=true := by decide +kernel
private theorem no127537a1 {u v:ℤ} : ¬ Parameters curve127537a1 u v := by
  apply misses (b:=box127537a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127537a1
private def shape127537o0 : Shape 127537:=doubleShape curve127537a0 curve127537a1 89 1433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no127537a0 no127537a1
private def curve127537a2 : Chart := ⟨127537,33517143,30839552,48674180700427694648680869732710396312088210241,6863830458312534953124702846323337405250352031,239212222745636219654811660214997330320810131709224,1583231808706826444826057618622459253652831574,223260762786206954894519827484231538002957995,1885573633253270930849,14671439253485113210736466783600176459871171063589130924501175189034233,369355365246238529366,2873913120438249406877508612652994423863001367301778622411845875760773,196427,13,8⟩
private def box127537a2 := curve127537a2.asBox
private theorem pass127537a2 : window curve127537a2 box127537a2 qs29 0 9=true := by decide +kernel
private theorem no127537a2 {u v:ℤ} : ¬ Parameters curve127537a2 u v := by
  apply misses (b:=box127537a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127537a2
private def curve127537a3 : Chart := ⟨127537,33517143,30839552,14469383515379305130247735298745003798658626814800443173339886463725816,2040412264915491639859020190783550817720772576416726887812657998703071,71110665709521411720162089122787964450271792306577041997869117937963881101,-5822391253260515721968774896318830460048090497792615510274790389825839,-821049391058179339177121903316899130399570099893786839418396543577698,523484493421600301033257333425997,-14979244990734976609046149248794958206863135087867098396429108188785800831736015606695084820558584296913878,-1440673020685941724126767728418868,41224132518891659368114763629648174127661014879226063898187605645213667466722866253545682644402389901279965,196427,14,7⟩
private def box127537a3 := curve127537a3.asBox
private theorem pass127537a3 : window curve127537a3 box127537a3 qs29 0 8=true := by decide +kernel
private theorem no127537a3 {u v:ℤ} : ¬ Parameters curve127537a3 u v := by
  apply misses (b:=box127537a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127537a3
private def shape127537o1 : Shape 127537:=doubleShape curve127537a2 curve127537a3 89 1433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no127537a2 no127537a3
theorem viaConic127537 : PowerfulEuclid.Cube.Primitive.SquareGoal 127537:=squareGoal (by decide +kernel) (clearNorm 127537 89 (by norm_num) (by decide) (by decide) [shape127537o0,shape127537o1] (by decide +kernel))
private def curve127601a0 : Chart := ⟨127601,22142495,39841076,57201789536132,11040533281231,139391114574975049,2267729160105,437695034858,-13533,-74784353118623666621,-59827,-330608401243471373896,196353,15,13⟩
private def box127601a0 := curve127601a0.asBox
private theorem pass127601a0 : window curve127601a0 box127601a0 qs29 0 14=true := by decide +kernel
private theorem no127601a0 {u v:ℤ} : ¬ Parameters curve127601a0 u v := by
  apply misses (b:=box127601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127601a0
private def shape127601o0 : Shape 127601:=primeShape curve127601a0 (by
  constructor
  · change Nat.Prime 127601;norm_num
  · decide +kernel) no127601a0
theorem viaConic127601 : PowerfulEuclid.Cube.Primitive.SquareGoal 127601:=squareGoal (by decide +kernel) (clearNorm 127601 127601 (by norm_num) (by decide) (by decide) [shape127601o0] (by decide +kernel))
private def curve127649a0 : Chart := ⟨127649,34294700,30063607,3087,100,17547350,710,23,0,1,1,4035832,196297,15,6⟩
private def box127649a0 := curve127649a0.asBox
private theorem pass127649a0 : window curve127649a0 box127649a0 qs29 0 7=true := by decide +kernel
private theorem no127649a0 {u v:ℤ} : ¬ Parameters curve127649a0 u v := by
  apply misses (b:=box127649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127649a0
private def shape127649o0 : Shape 127649:=primeShape curve127649a0 (by
  constructor
  · change Nat.Prime 127649;norm_num
  · decide +kernel) no127649a0
theorem viaConic127649 : PowerfulEuclid.Cube.Primitive.SquareGoal 127649:=squareGoal (by decide +kernel) (clearNorm 127649 127649 (by norm_num) (by decide) (by decide) [shape127649o0] (by decide +kernel))
private def curve127681a0 : Chart := ⟨127681,8498240,44825121,16877011025719,1399600378880,16920451424144520,2641440959852,219053110919,9119,24149299356257858270,18191,48174131438719892509,196260,40,10⟩
private def box127681a0 := curve127681a0.asBox
private theorem pass127681a0 : window curve127681a0 box127681a0 qs29 0 11=true := by decide +kernel
private theorem no127681a0 {u v:ℤ} : ¬ Parameters curve127681a0 u v := by
  apply misses (b:=box127681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass127681a0
private def shape127681o0 : Shape 127681:=primeShape curve127681a0 (by
  constructor
  · change Nat.Prime 127681;norm_num
  · decide +kernel) no127681a0
theorem viaConic127681 : PowerfulEuclid.Cube.Primitive.SquareGoal 127681:=squareGoal (by decide +kernel) (clearNorm 127681 127681 (by norm_num) (by decide) (by decide) [shape127681o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,0,0,3,5,13,3,7,43,3,31,11,3,23,5,3,0,229,3,5,0,3,11,0,3,0,277,3,7,5]
private def accepted : List ℕ:=[127249,127297,127313,127537,127601,127649,127681]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7953+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7953 {b : ℕ} (lo : 127249≤b) (hi : b<127761) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7953,by omega⟩
  have eq : 16*(7953+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic127249
  · exact viaConic127297
  · exact viaConic127313
  · exact viaConic127537
  · exact viaConic127601
  · exact viaConic127649
  · exact viaConic127681
#print axioms conicRange7953
end PrimeQuartic191889.AllSmall
