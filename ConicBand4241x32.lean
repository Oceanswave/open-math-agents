import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape67937o0 : Shape 67937:=badShape 67937 41 5896847 16696888 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve67937a0 : Chart := ⟨67937,14933248,9516143,1756981849778295051106515664960378639,645217889542611909584760257548703328,4278577612324985310379234901860463452408,-32883174684679923517450568897783184,-12075715280830857154650290666107409,-7740787493808187,619856306136667438206882694312965144225165221401597520,18057367403308769,-1445973431788540502645356346245844244214756145049563363,315027,29,13⟩
private def box67937a0 := curve67937a0.asBox
private theorem pass67937a0 : window curve67937a0 box67937a0 qs29 0 14=true := by decide +kernel
private theorem no67937a0 {u v:ℤ} : ¬ Parameters curve67937a0 u v := by
  apply misses (b:=box67937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67937a0
private def curve67937a1 : Chart := ⟨67937,14933248,9516143,31344434902092258703202812115284306339096973935954820087,11510642605085822689494509626210473264122313706141562208,76329529220847580336348256825801019893061315855765783889928,-1368804306919483367511977590078884099755576222213799305,-502667131261653925733641303929282982467159643901691097,5263240119627650196086719,-17543921934113135543987858064734996929450797955472866990233824869154855835901206188,75460161218702050410920552,-251530834137614408588505903864911376823580349575989698383110956769566688360177056225,315027,22,17⟩
private def box67937a1 := curve67937a1.asBox
private theorem pass67937a1 : window curve67937a1 box67937a1 qs29 0 18=true := by decide +kernel
private theorem no67937a1 {u v:ℤ} : ¬ Parameters curve67937a1 u v := by
  apply misses (b:=box67937a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67937a1
private def shape67937o1 : Shape 67937:=doubleShape curve67937a0 curve67937a1 41 1657 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no67937a0 no67937a1
theorem viaConic67937 : PowerfulEuclid.Cube.Primitive.SquareGoal 67937:=squareGoal (by decide +kernel) (clearNorm 67937 41 (by norm_num) (by decide) (by decide) [shape67937o0,shape67937o1] (by decide +kernel))
private def curve68017a0 : Chart := ⟨68017,17179137,4420988,250593266568905557032454288928667127,162981585514056185528137907946593696,511218039033597448066515297102916369033,61005465112617696935776048947078750,39676913770318376025207873013453063,-1439930871706727,-179203776770872224324105437123430641677859990046036535,-7843022203133570,-976087969024115064916012379174943778776307112261427513,314749,37,13⟩
private def box68017a0 := curve68017a0.asBox
private theorem pass68017a0 : window curve68017a0 box68017a0 qs29 0 14=true := by decide +kernel
private theorem no68017a0 {u v:ℤ} : ¬ Parameters curve68017a0 u v := by
  apply misses (b:=box68017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68017a0
private def curve68017a1 : Chart := ⟨68017,17179137,4420988,75406555898929766552738108727519015197879807568859823,49043137520496670490966439061493520022895202518823648,153831713833469743431119462397407179561136276894068142289,17071959993575701358109075390603397516676405144051066,11103311532110879929008885281546264957519742873289103,2131771478048813804667769,74243904732036787654715324586138029431896709099821164590599882149078780187761048,-1707861684604061315633059,-59480259264607878352883814638169405133449613653428537565023150849351083316367057,314749,32,16⟩
private def box68017a1 := curve68017a1.asBox
private theorem pass68017a1 : window curve68017a1 box68017a1 qs29 0 17=true := by decide +kernel
private theorem no68017a1 {u v:ℤ} : ¬ Parameters curve68017a1 u v := by
  apply misses (b:=box68017a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68017a1
private def shape68017o0 : Shape 68017:=doubleShape curve68017a0 curve68017a1 17 4001 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no68017a0 no68017a1
private def shape68017o1 : Shape 68017:=badShape 68017 17 6129343 16646292 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic68017 : PowerfulEuclid.Cube.Primitive.SquareGoal 68017:=squareGoal (by decide +kernel) (clearNorm 68017 17 (by norm_num) (by decide) (by decide) [shape68017o0,shape68017o1] (by decide +kernel))
private def curve68113a0 : Chart := ⟨68113,17757521,820116,12231071023837209307657785,329506596547147562000384,51458435868810222674583881087,-726859921459821536896259,-19581697990305161807863,-47111479867,144068675187472655444421900164290029894,4174005869,-12764266744946518686738748176328405655,314416,13,12⟩
private def box68113a0 := curve68113a0.asBox
private theorem pass68113a0 : window curve68113a0 box68113a0 qs29 0 13=true := by decide +kernel
private theorem no68113a0 {u v:ℤ} : ¬ Parameters curve68113a0 u v := by
  apply misses (b:=box68113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68113a0
private def shape68113o0 : Shape 68113:=primeShape curve68113a0 (by
  constructor
  · change Nat.Prime 68113;norm_num
  · decide +kernel) no68113a0
theorem viaConic68113 : PowerfulEuclid.Cube.Primitive.SquareGoal 68113:=squareGoal (by decide +kernel) (clearNorm 68113 68113 (by norm_num) (by decide) (by decide) [shape68113o0] (by decide +kernel))
private def shape68129o0 : Shape 68129:=badShape 68129 193 4189705 17282108 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve68129a0 : Chart := ⟨68129,17163380,4652233,143288254863756822936127900772582115439617,21368512607256471746895288141632846287610,562196030513311043883381995549538969587917780,43210265934993093302999583442316385249256,6443927405443983608969724019637233292433,1925132930625111178,326380981145214106766044504808028853444925663259284655172785515,8449009981843314999,1432418574173113288829343167699004576256313484973032341311001587,314361,24,8⟩
private def box68129a0 := curve68129a0.asBox
private theorem pass68129a0 : window curve68129a0 box68129a0 qs29 0 9=true := by decide +kernel
private theorem no68129a0 {u v:ℤ} : ¬ Parameters curve68129a0 u v := by
  apply misses (b:=box68129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68129a0
private def curve68129a1 : Chart := ⟨68129,17163380,4652233,6311868092464415362043343782501487351546508784469080244332738050561,941286032392602695740134038203529287739000369045727344003210580130,24764815441999457459804838196456944189962308228570346492813161172864360,1580698752646065225222797058038826722968558921563996288864358056436,235728889686795867542204135637612841730936075099577421200471650921,24292029829891079577986533104341,150657271513088419482043174201122428164272326683486802939283074259086965140309813385601122269921068872,-25456255092433498782386344337131,-157877705651754893846623986180444265137431527871011855456523289074953029364067289949213864517337877813,314361,14,14⟩
private def box68129a1 := curve68129a1.asBox
private theorem pass68129a1 : window curve68129a1 box68129a1 qs29 0 15=true := by decide +kernel
private theorem no68129a1 {u v:ℤ} : ¬ Parameters curve68129a1 u v := by
  apply misses (b:=box68129a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68129a1
private def shape68129o1 : Shape 68129:=doubleShape curve68129a0 curve68129a1 193 353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no68129a0 no68129a1
theorem viaConic68129 : PowerfulEuclid.Cube.Primitive.SquareGoal 68129:=squareGoal (by decide +kernel) (clearNorm 68129 193 (by norm_num) (by decide) (by decide) [shape68129o0,shape68129o1] (by decide +kernel))
private def curve68161a0 : Chart := ⟨68161,14182335,10748584,69188518091,157636053,260109107708316,-20643556872,-47033365,-383,29723834361815909,4593,-356453188573943786,314250,18,12⟩
private def box68161a0 := curve68161a0.asBox
private theorem pass68161a0 : window curve68161a0 box68161a0 qs29 0 13=true := by decide +kernel
private theorem no68161a0 {u v:ℤ} : ¬ Parameters curve68161a0 u v := by
  apply misses (b:=box68161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68161a0
private def shape68161o0 : Shape 68161:=primeShape curve68161a0 (by
  constructor
  · change Nat.Prime 68161;norm_num
  · decide +kernel) no68161a0
theorem viaConic68161 : PowerfulEuclid.Cube.Primitive.SquareGoal 68161:=squareGoal (by decide +kernel) (clearNorm 68161 68161 (by norm_num) (by decide) (by decide) [shape68161o0] (by decide +kernel))
private def curve68209a0 : Chart := ⟨68209,16705673,6185520,191867778716106339,10516507350184576,766929204817969145705,-42203519297719156,-2313226451403445,184280,-31087092091787722033502247,-7544657,1272744991100232686966122001,314084,16,12⟩
private def box68209a0 := curve68209a0.asBox
private theorem pass68209a0 : window curve68209a0 box68209a0 qs29 0 13=true := by decide +kernel
private theorem no68209a0 {u v:ℤ} : ¬ Parameters curve68209a0 u v := by
  apply misses (b:=box68209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass68209a0
private def shape68209o0 : Shape 68209:=primeShape curve68209a0 (by
  constructor
  · change Nat.Prime 68209;norm_num
  · decide +kernel) no68209a0
theorem viaConic68209 : PowerfulEuclid.Cube.Primitive.SquareGoal 68209:=squareGoal (by decide +kernel) (clearNorm 68209 68209 (by norm_num) (by decide) (by decide) [shape68209o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,13,29,3,7,0,3,11,5,3,0,7,3,5,13,3,0,0,3,0,79,3,0,5,3,7,67,3,5,11,3,29]
private def accepted : List ℕ:=[67937,68017,68113,68129,68161,68209]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4241+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4241 {b : ℕ} (lo : 67857≤b) (hi : b<68369) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4241,by omega⟩
  have eq : 16*(4241+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic67937
  · exact viaConic68017
  · exact viaConic68113
  · exact viaConic68129
  · exact viaConic68161
  · exact viaConic68209
#print axioms conicRange4241
end PrimeQuartic191889.AllSmall
