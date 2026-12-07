import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape71009o0 : Shape 71009:=badShape 71009 17 5876948 17986345 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve71009a0 : Chart := ⟨71009,17302700,7659223,1560147173209081682344275961298553834,631561982347241814966110392290080575,4485592491600835451716235572988873202380,15195185338370132586671984133143645,6151151339584994556951802911438314,2246167828472342,98130147540950789276115577948373619563273294929964267,-15638863089079585,-683227639026353284895647497692270514741546688709193138,304749,18,17⟩
private def box71009a0 := curve71009a0.asBox
private theorem pass71009a0 : window curve71009a0 box71009a0 qs29 0 18=true := by decide +kernel
private theorem no71009a0 {u v:ℤ} : ¬ Parameters curve71009a0 u v := by
  apply misses (b:=box71009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71009a0
private def curve71009a1 : Chart := ⟨71009,17302700,7659223,28742082452042668361537551774658454060844418543926759,11635060381831269249677310578791561585516838214639700,82636607290099042147153243828073881641899536394104306270,-8433549515551586395082856994682819042716478643453710,-3413978719542394545168540629638215513642962297553361,1495772836131598731315406,-36268557996948921174466410370099591377849036468055745160339940425418602182694587,-1247267707479142554360507,30242962095381218694667272927807214590392116213223889668062625165809007042779435,304749,23,13⟩
private def box71009a1 := curve71009a1.asBox
private theorem pass71009a1 : window curve71009a1 box71009a1 qs29 0 14=true := by decide +kernel
private theorem no71009a1 {u v:ℤ} : ¬ Parameters curve71009a1 u v := by
  apply misses (b:=box71009a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71009a1
private def shape71009o1 : Shape 71009:=doubleShape curve71009a0 curve71009a1 17 4177 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no71009a0 no71009a1
theorem viaConic71009 : PowerfulEuclid.Cube.Primitive.SquareGoal 71009:=squareGoal (by decide +kernel) (clearNorm 71009 17 (by norm_num) (by decide) (by decide) [shape71009o0,shape71009o1] (by decide +kernel))
private def curve71089a0 : Chart := ⟨71089,14127895,12635712,24116190617872919823272,19358324880879089485,90580618237589377910463465,10096751310657723027619,8104770575511127453,-429294807,-16280354866889474845103794935636839,-4456742719,-169015212466210617808964064358385206,304492,67,3⟩
private def box71089a0 := curve71089a0.asBox
private theorem pass71089a0 : window curve71089a0 box71089a0 qs29 0 4=true := by decide +kernel
private theorem no71089a0 {u v:ℤ} : ¬ Parameters curve71089a0 u v := by
  apply misses (b:=box71089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71089a0
private def shape71089o0 : Shape 71089:=primeShape curve71089a0 (by
  constructor
  · change Nat.Prime 71089;norm_num
  · decide +kernel) no71089a0
theorem viaConic71089 : PowerfulEuclid.Cube.Primitive.SquareGoal 71089:=squareGoal (by decide +kernel) (clearNorm 71089 71089 (by norm_num) (by decide) (by decide) [shape71089o0] (by decide +kernel))
private def curve71153a0 : Chart := ⟨71153,17017801,8403824,1960195523237,324936576000,7272301858423537,948828218512,157284816173,-13967,-49165813532738156677,20373,71715838698537586166,304287,18,13⟩
private def box71153a0 := curve71153a0.asBox
private theorem pass71153a0 : window curve71153a0 box71153a0 qs29 0 14=true := by decide +kernel
private theorem no71153a0 {u v:ℤ} : ¬ Parameters curve71153a0 u v := by
  apply misses (b:=box71153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71153a0
private def shape71153o0 : Shape 71153:=primeShape curve71153a0 (by
  constructor
  · change Nat.Prime 71153;norm_num
  · decide +kernel) no71153a0
theorem viaConic71153 : PowerfulEuclid.Cube.Primitive.SquareGoal 71153:=squareGoal (by decide +kernel) (clearNorm 71153 71153 (by norm_num) (by decide) (by decide) [shape71153o0] (by decide +kernel))
private def curve71233a0 : Chart := ⟨71233,12977729,13893336,142058533763473103977,5021719821206089,511741033843333096322604,-65101208325599721737,-2301305099892496,20695409,-4853398789720999067007326858732,474356756,-111244117256459114313934177234177,304030,48,4⟩
private def box71233a0 := curve71233a0.asBox
private theorem pass71233a0 : window curve71233a0 box71233a0 qs29 0 5=true := by decide +kernel
private theorem no71233a0 {u v:ℤ} : ¬ Parameters curve71233a0 u v := by
  apply misses (b:=box71233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71233a0
private def shape71233o0 : Shape 71233:=primeShape curve71233a0 (by
  constructor
  · change Nat.Prime 71233;norm_num
  · decide +kernel) no71233a0
theorem viaConic71233 : PowerfulEuclid.Cube.Primitive.SquareGoal 71233:=squareGoal (by decide +kernel) (clearNorm 71233 71233 (by norm_num) (by decide) (by decide) [shape71233o0] (by decide +kernel))
private def curve71249a0 : Chart := ⟨71249,17795545,6708832,89972507611841,159536374416,379292520112846171,-27335033199182,-48469607071,-82154,9467008624806836445525,157209,-18115964638328723504206,303979,16,12⟩
private def box71249a0 := curve71249a0.asBox
private theorem pass71249a0 : window curve71249a0 box71249a0 qs29 0 13=true := by decide +kernel
private theorem no71249a0 {u v:ℤ} : ¬ Parameters curve71249a0 u v := by
  apply misses (b:=box71249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71249a0
private def shape71249o0 : Shape 71249:=primeShape curve71249a0 (by
  constructor
  · change Nat.Prime 71249;norm_num
  · decide +kernel) no71249a0
theorem viaConic71249 : PowerfulEuclid.Cube.Primitive.SquareGoal 71249:=squareGoal (by decide +kernel) (clearNorm 71249 71249 (by norm_num) (by decide) (by decide) [shape71249o0] (by decide +kernel))
private def curve71329a0 : Chart := ⟨71329,15694767,10797400,684231025375313,156367715557887,2157229300820630340,-54805924894429,-12524830001794,125260,-21643797719070178487569,331731,-57320123432419522432219,303723,19,14⟩
private def box71329a0 := curve71329a0.asBox
private theorem pass71329a0 : window curve71329a0 box71329a0 qs29 0 15=true := by decide +kernel
private theorem no71329a0 {u v:ℤ} : ¬ Parameters curve71329a0 u v := by
  apply misses (b:=box71329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71329a0
private def shape71329o0 : Shape 71329:=primeShape curve71329a0 (by
  constructor
  · change Nat.Prime 71329;norm_num
  · decide +kernel) no71329a0
theorem viaConic71329 : PowerfulEuclid.Cube.Primitive.SquareGoal 71329:=squareGoal (by decide +kernel) (clearNorm 71329 71329 (by norm_num) (by decide) (by decide) [shape71329o0] (by decide +kernel))
private def shape71377o0 : Shape 71377:=badShape 71377 137 8503687 17068392 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve71377a0 : Chart := ⟨71377,15879952,10557927,42100278695331309984403400535781674869,12701616498497169691691476371536083608,119552094982986187074769100550164097079744,-3350686912882399784782209252564379888,-1010899250381570824534334791183866787,-14058780351719047,133768456294332798472518167347651187660642290910942714612,-175606151611326647,1670882055850840782794781280062116944002303075074704639595,303570,43,7⟩
private def box71377a0 := curve71377a0.asBox
private theorem pass71377a0 : window curve71377a0 box71377a0 qs29 0 8=true := by decide +kernel
private theorem no71377a0 {u v:ℤ} : ¬ Parameters curve71377a0 u v := by
  apply misses (b:=box71377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71377a0
private def curve71377a1 : Chart := ⟨71377,15879952,10557927,7626740773803707427197691283014397996189865287701941495822221,2300980882890182965824245195475947605280645662305253715777112,21657643741477356494893265392090068547186641599420583327443273744,-1760257292456716193325600162517238181358384111342929763869853,-531068053712137685558521584163329495766193266719979289650835,-27537725037281082544135477401,137650068404767330323055491637173353672072105328816960382069225692488587930096427091046146631,-6739227898913351243771695681,33686703604777171395434673228247574287537910943131343677006597927813097515041157355286046710,303570,21,14⟩
private def box71377a1 := curve71377a1.asBox
private theorem pass71377a1 : window curve71377a1 box71377a1 qs29 0 15=true := by decide +kernel
private theorem no71377a1 {u v:ℤ} : ¬ Parameters curve71377a1 u v := by
  apply misses (b:=box71377a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass71377a1
private def shape71377o1 : Shape 71377:=doubleShape curve71377a0 curve71377a1 137 521 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no71377a0 no71377a1
theorem viaConic71377 : PowerfulEuclid.Cube.Primitive.SquareGoal 71377:=squareGoal (by decide +kernel) (clearNorm 71377 137 (by norm_num) (by decide) (by decide) [shape71377o0,shape71377o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,11,3,13,0,3,19,7,3,0,5,3,11,0,3,5,13,3,0,0,3,7,83,3,0,5,3,0,7,3,5]
private def accepted : List ℕ:=[71009,71089,71153,71233,71249,71329,71377]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4433+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4433 {b : ℕ} (lo : 70929≤b) (hi : b<71441) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4433,by omega⟩
  have eq : 16*(4433+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic71009
  · exact viaConic71089
  · exact viaConic71153
  · exact viaConic71233
  · exact viaConic71249
  · exact viaConic71329
  · exact viaConic71377
#print axioms conicRange4433
end PrimeQuartic191889.AllSmall
