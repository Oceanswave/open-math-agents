import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve132481a0 : Chart := ⟨132481,42391079,22982580,1152878281309326297757905056536081038843292445107,196182074773760627477140970141165002718074048985,6656991427953493859962417588840726155117485300780364,354619257796819303334038311336742374166363619147,60344567919434106483382238777929021294254630428,-6946575752664074274535,-14224192875894758219223893136895696496789398306337383746753128193519977541,-9388569433008746677016,-19224554255041509269163478068731952210005943555172926277112931584773806833,190903,11,8⟩
private def box132481a0 := curve132481a0.asBox
private theorem pass132481a0 : window curve132481a0 box132481a0 qs29 0 9=true := by decide +kernel
private theorem no132481a0 {u v:ℤ} : ¬ Parameters curve132481a0 u v := by
  apply misses (b:=box132481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132481a0
private def curve132481a1 : Chart := ⟨132481,42391079,22982580,10156698115865742046816288994078173967584013343890239338207900489,1728336919362966239405898397919629776871611102699813739951481765,58647173299276432259485385184656471795433244823175432028386173124928,874325004063952499771222063809651251638026965830959809771111808,148781441252583517560056249546306677130600661939968075360378489,-658990994567313049726657838169,-3326954939256580401018772127918984516440694286399069666006815449060664511162549797601616270501129,-274176966620403044364229881463,-1384198601874766368061829148451855911728477873285827238299075369074161783463676431397094010847454,190903,16,5⟩
private def box132481a1 := curve132481a1.asBox
private theorem pass132481a1 : window curve132481a1 box132481a1 qs29 0 6=true := by decide +kernel
private theorem no132481a1 {u v:ℤ} : ¬ Parameters curve132481a1 u v := by
  apply misses (b:=box132481a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132481a1
private def shape132481o0 : Shape 132481:=doubleShape curve132481a0 curve132481a1 17 7793 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no132481a0 no132481a1
private def shape132481o1 : Shape 132481:=badShape 132481 17 27136665 39859804 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic132481 : PowerfulEuclid.Cube.Primitive.SquareGoal 132481:=squareGoal (by decide +kernel) (clearNorm 132481 17 (by norm_num) (by decide) (by decide) [shape132481o0,shape132481o1] (by decide +kernel))
private def curve132529a0 : Chart := ⟨132529,47229920,9852183,84233545877,30285104848,491451959510208,-14300153861,-5141439251,767,-63992939842547168,2789,-232694014629548959,190851,10,9⟩
private def box132529a0 := curve132529a0.asBox
private theorem pass132529a0 : window curve132529a0 box132529a0 qs29 0 10=true := by decide +kernel
private theorem no132529a0 {u v:ℤ} : ¬ Parameters curve132529a0 u v := by
  apply misses (b:=box132529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132529a0
private def shape132529o0 : Shape 132529:=primeShape curve132529a0 (by
  constructor
  · change Nat.Prime 132529;norm_num
  · decide +kernel) no132529a0
theorem viaConic132529 : PowerfulEuclid.Cube.Primitive.SquareGoal 132529:=squareGoal (by decide +kernel) (clearNorm 132529 132529 (by norm_num) (by decide) (by decide) [shape132529o0] (by decide +kernel))
private def curve132577a0 : Chart := ⟨132577,3576663,48140092,5248020445196028918862695693694177183876036,129758746958001273723767306200769135479569,5734341826160214255377556397897949219957994843,-2039466544596445515771702083567794077336405,-50426370486389057262075505083817715127929,1318682537918666140,-2938629948774576267156266686826563914676012792395414405447612643,-21319003034598783493,47508523844085444888231319931217968623204194399973309906154519300,190799,153,2⟩
private def box132577a0 := curve132577a0.asBox
private theorem pass132577a0 : window curve132577a0 box132577a0 qs29 0 3=true := by decide +kernel
private theorem no132577a0 {u v:ℤ} : ¬ Parameters curve132577a0 u v := by
  apply misses (b:=box132577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132577a0
private def curve132577a1 : Chart := ⟨132577,3576663,48140092,1033408193953677847595827839355215682699045029479329350948681695641832,25551301437155813437727672534502929188756172595005674779533549598021,1129171635661170070407075267538897841916774170957836013821413076982387841,317029455538658511650559185514019795832599215581552124649864631924155,7838640365269595472899007021608708618958368697114722456051691112433,132887950560150968587968034592197,46033423872325089566844922592119230808248345132234694903982587482262783801601103269507784607375038597326,57617111198293400332932857696394,19959017284184651794751632041178607479708516751621208524703645738925403917532653361896671241715031638185,190799,23,16⟩
private def box132577a1 := curve132577a1.asBox
private theorem pass132577a1 : window curve132577a1 box132577a1 qs29 0 17=true := by decide +kernel
private theorem no132577a1 {u v:ℤ} : ¬ Parameters curve132577a1 u v := by
  apply misses (b:=box132577a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132577a1
private def shape132577o0 : Shape 132577:=doubleShape curve132577a0 curve132577a1 233 569 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no132577a0 no132577a1
private def shape132577o1 : Shape 132577:=badShape 132577 233 11591657 46860372 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic132577 : PowerfulEuclid.Cube.Primitive.SquareGoal 132577:=squareGoal (by decide +kernel) (clearNorm 132577 233 (by norm_num) (by decide) (by decide) [shape132577o0,shape132577o1] (by decide +kernel))
private def curve132689a0 : Chart := ⟨132689,42152263,23650760,9606213292522368457,1496651408377257753,55814890151866829424700,-1798388773675312953,-280189603225462544,-15089325,157670790326178583006880109358,-35937547,375517224121966234884804671741,190678,15,6⟩
private def box132689a0 := curve132689a0.asBox
private theorem pass132689a0 : window curve132689a0 box132689a0 qs29 0 7=true := by decide +kernel
private theorem no132689a0 {u v:ℤ} : ¬ Parameters curve132689a0 u v := by
  apply misses (b:=box132689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132689a0
private def shape132689o0 : Shape 132689:=primeShape curve132689a0 (by
  constructor
  · change Nat.Prime 132689;norm_num
  · decide +kernel) no132689a0
theorem viaConic132689 : PowerfulEuclid.Cube.Primitive.SquareGoal 132689:=squareGoal (by decide +kernel) (clearNorm 132689 132689 (by norm_num) (by decide) (by decide) [shape132689o0] (by decide +kernel))
private def curve132721a0 : Chart := ⟨132721,47982844,5958945,3320662506327815,958342896317002,21144787634645732232,666665384263412,192399569065455,554192,2352592710071944258834169,-568023,-2411306494776532309625114,190644,10,8⟩
private def box132721a0 := curve132721a0.asBox
private theorem pass132721a0 : window curve132721a0 box132721a0 qs29 0 9=true := by decide +kernel
private theorem no132721a0 {u v:ℤ} : ¬ Parameters curve132721a0 u v := by
  apply misses (b:=box132721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132721a0
private def shape132721o0 : Shape 132721:=primeShape curve132721a0 (by
  constructor
  · change Nat.Prime 132721;norm_num
  · decide +kernel) no132721a0
theorem viaConic132721 : PowerfulEuclid.Cube.Primitive.SquareGoal 132721:=squareGoal (by decide +kernel) (clearNorm 132721 132721 (by norm_num) (by decide) (by decide) [shape132721o0] (by decide +kernel))
private def curve132817a0 : Chart := ⟨132817,47606247,8751248,4688004075978883075628,150614296988049759807,32137557224028089708340477,-2104052849341757634971,-67598158105940022907,300083374,-4328360855063443817043079399601671,-924799537,13339179913151726118711770208921549,190540,11,5⟩
private def box132817a0 := curve132817a0.asBox
private theorem pass132817a0 : window curve132817a0 box132817a0 qs29 0 6=true := by decide +kernel
private theorem no132817a0 {u v:ℤ} : ¬ Parameters curve132817a0 u v := by
  apply misses (b:=box132817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132817a0
private def shape132817o0 : Shape 132817:=primeShape curve132817a0 (by
  constructor
  · change Nat.Prime 132817;norm_num
  · decide +kernel) no132817a0
theorem viaConic132817 : PowerfulEuclid.Cube.Primitive.SquareGoal 132817:=squareGoal (by decide +kernel) (clearNorm 132817 132817 (by norm_num) (by decide) (by decide) [shape132817o0] (by decide +kernel))
private def curve132833a0 : Chart := ⟨132833,38152361,29802404,358338357833255195679,136741232952249318875,1124728372123402565421224,-113847405346999334291,-43443952441193147456,-27051112,9666352120208945791395321427177,255450233,-91281715197786294740722830680020,190523,22,7⟩
private def box132833a0 := curve132833a0.asBox
private theorem pass132833a0 : window curve132833a0 box132833a0 qs29 0 8=true := by decide +kernel
private theorem no132833a0 {u v:ℤ} : ¬ Parameters curve132833a0 u v := by
  apply misses (b:=box132833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass132833a0
private def shape132833o0 : Shape 132833:=primeShape curve132833a0 (by
  constructor
  · change Nat.Prime 132833;norm_num
  · decide +kernel) no132833a0
theorem viaConic132833 : PowerfulEuclid.Cube.Primitive.SquareGoal 132833:=squareGoal (by decide +kernel) (clearNorm 132833 132833 (by norm_num) (by decide) (by decide) [shape132833o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,31,3,7,19,3,0,37,3,0,5,3,0,67,3,5,23,3,181,0,3,0,11,3,7,5,3,0,0,3,5]
private def accepted : List ℕ:=[132481,132529,132577,132689,132721,132817,132833]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8273+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8273 {b : ℕ} (lo : 132369≤b) (hi : b<132881) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8273,by omega⟩
  have eq : 16*(8273+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic132481
  · exact viaConic132529
  · exact viaConic132577
  · exact viaConic132689
  · exact viaConic132721
  · exact viaConic132817
  · exact viaConic132833
#print axioms conicRange8273
end PrimeQuartic191889.AllSmall
