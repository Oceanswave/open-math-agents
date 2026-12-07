import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve84401a0 : Chart := ⟨84401,21516055,11759776,5338352,1009449,21552214987,-556745,-105277,3,-6743141666,-35,78669986103,267711,16,11⟩
private def box84401a0 := curve84401a0.asBox
private theorem pass84401a0 : window curve84401a0 box84401a0 qs29 0 12=true := by decide +kernel
private theorem no84401a0 {u v:ℤ} : ¬ Parameters curve84401a0 u v := by
  apply misses (b:=box84401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84401a0
private def shape84401o0 : Shape 84401:=primeShape curve84401a0 (by
  constructor
  · change Nat.Prime 84401;norm_num
  · decide +kernel) no84401a0
theorem viaConic84401 : PowerfulEuclid.Cube.Primitive.SquareGoal 84401:=squareGoal (by decide +kernel) (clearNorm 84401 84401 (by norm_num) (by decide) (by decide) [shape84401o0] (by decide +kernel))
private def curve84449a0 : Chart := ⟨84449,8827832,22898225,8555726612034,5995617041,25374235217549030,3071469736831,2152401208,31961,291140526040091822595,15435,140601170784043593184,267597,16,15⟩
private def box84449a0 := curve84449a0.asBox
private theorem pass84449a0 : window curve84449a0 box84449a0 qs29 0 16=true := by decide +kernel
private theorem no84449a0 {u v:ℤ} : ¬ Parameters curve84449a0 u v := by
  apply misses (b:=box84449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84449a0
private def shape84449o0 : Shape 84449:=primeShape curve84449a0 (by
  constructor
  · change Nat.Prime 84449;norm_num
  · decide +kernel) no84449a0
theorem viaConic84449 : PowerfulEuclid.Cube.Primitive.SquareGoal 84449:=squareGoal (by decide +kernel) (clearNorm 84449 84449 (by norm_num) (by decide) (by decide) [shape84449o0] (by decide +kernel))
private def curve84481a0 : Chart := ⟨84481,11462175,21715496,5111704,458487,13975142247,-142775,-12806,1,-390339686,-125,48792460751,267521,86,2⟩
private def box84481a0 := curve84481a0.asBox
private theorem pass84481a0 : window curve84481a0 box84481a0 qs29 0 3=true := by decide +kernel
private theorem no84481a0 {u v:ℤ} : ¬ Parameters curve84481a0 u v := by
  apply misses (b:=box84481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84481a0
private def shape84481o0 : Shape 84481:=primeShape curve84481a0 (by
  constructor
  · change Nat.Prime 84481;norm_num
  · decide +kernel) no84481a0
theorem viaConic84481 : PowerfulEuclid.Cube.Primitive.SquareGoal 84481:=squareGoal (by decide +kernel) (clearNorm 84481 84481 (by norm_num) (by decide) (by decide) [shape84481o0] (by decide +kernel))
private def curve84529a0 : Chart := ⟨84529,24575615,108108,928951218498505982382095766262487289947491181,684861080280602367109419538469340172492105439,3089200966105428124260088482425275292795820964884,25444961986337711699786169336429301934841890,18759073465481582152715310286538563300595131,-270784969384672720341,-22912876469975527675685998360559840830140683872291890656343618210305,-79007589338428432219,-6685345714777455278533819588392179115640324674208079830950634379756,267407,22,12⟩
private def box84529a0 := curve84529a0.asBox
private theorem pass84529a0 : window curve84529a0 box84529a0 qs29 0 13=true := by decide +kernel
private theorem no84529a0 {u v:ℤ} : ¬ Parameters curve84529a0 u v := by
  apply misses (b:=box84529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84529a0
private def curve84529a1 : Chart := ⟨84529,24575615,108108,4092145882785006891278429013107268289202568077530251247684563119735687,3016898405580234515755703796784979731968597827794943589725023447049107,13608315229917668710651716879060274867450096012430697572200797737182827816,365365159815217485568130472396562711319349952836552291184436765733828,269362236751667689303985701176361937104433045977365098020358510041931,589458436826835977054721851335015,716198773975642562803040291058919038384597518254636278312164400177485386173453289124807664774728171447854,-224252106818118841721901826299501,-272468886575243569456632909128063644799895207867170001337706005858796803343984261225602585071568203775057,267407,18,15⟩
private def box84529a1 := curve84529a1.asBox
private theorem pass84529a1 : window curve84529a1 box84529a1 qs29 0 16=true := by decide +kernel
private theorem no84529a1 {u v:ℤ} : ¬ Parameters curve84529a1 u v := by
  apply misses (b:=box84529a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84529a1
private def shape84529o0 : Shape 84529:=doubleShape curve84529a0 curve84529a1 137 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no84529a0 no84529a1
private def curve84529a2 : Chart := ⟨84529,21358700,12156417,6364605709317629940699253253036733793,2331357147206637917112562623297030692,19706732637664441338094565259393205858614,43059389982018978181193827960664988,15772668594689842261206589705526929,-19725196936421878,-2629858254620246333211569038015838144928535499437848179,12638940091850999,1685084363788084010880003231343522939995960561920858190,267407,22,11⟩
private def box84529a2 := curve84529a2.asBox
private theorem pass84529a2 : window curve84529a2 box84529a2 qs29 0 12=true := by decide +kernel
private theorem no84529a2 {u v:ℤ} : ¬ Parameters curve84529a2 u v := by
  apply misses (b:=box84529a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84529a2
private def curve84529a3 : Chart := ⟨84529,21358700,12156417,8870025264666053618680119449432737068668967525068579594828641,3249093147499899800888213171180229961617403022615663880401044,27464264773574403943510997964553684022076428114158185747821598942,-188514500160678377887041570177657543810952176249262188701242,-69052922894858163775368442655112424611569713367020707169767,-11705999354401516341982025967,6832763315884237836561402109019522888733822373544353050325186785172340376539335401555112916,45675865931917850862585233896,-26660891711351970755311236286825768493439178987535668196887585302941593051161662808479075311,267407,32,7⟩
private def box84529a3 := curve84529a3.asBox
private theorem pass84529a3 : window curve84529a3 box84529a3 qs29 0 8=true := by decide +kernel
private theorem no84529a3 {u v:ℤ} : ¬ Parameters curve84529a3 u v := by
  apply misses (b:=box84529a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84529a3
private def shape84529o1 : Shape 84529:=doubleShape curve84529a2 curve84529a3 137 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no84529a2 no84529a3
theorem viaConic84529 : PowerfulEuclid.Cube.Primitive.SquareGoal 84529:=squareGoal (by decide +kernel) (clearNorm 84529 137 (by norm_num) (by decide) (by decide) [shape84529o0,shape84529o1] (by decide +kernel))
private def curve84673a0 : Chart := ⟨84673,21656159,11750544,440806960970961588,6042455078125,2051331879879426014411,4550453988157811,62376314902,-3785970,-80171384039187699751070593,11263853,238522408953044131201302639,267066,17,8⟩
private def box84673a0 := curve84673a0.asBox
private theorem pass84673a0 : window curve84673a0 box84673a0 qs29 0 9=true := by decide +kernel
private theorem no84673a0 {u v:ℤ} : ¬ Parameters curve84673a0 u v := by
  apply misses (b:=box84673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84673a0
private def shape84673o0 : Shape 84673:=primeShape curve84673a0 (by
  constructor
  · change Nat.Prime 84673;norm_num
  · decide +kernel) no84673a0
theorem viaConic84673 : PowerfulEuclid.Cube.Primitive.SquareGoal 84673:=squareGoal (by decide +kernel) (clearNorm 84673 84673 (by norm_num) (by decide) (by decide) [shape84673o0] (by decide +kernel))
private def curve84737a0 : Chart := ⟨84737,17564132,17318873,441581761045971,818840296054,1847260681299730156,24139272800564,44762286467,-93305,-9422066373338712442986,424296,42845989753412167994311,266915,29,6⟩
private def box84737a0 := curve84737a0.asBox
private theorem pass84737a0 : window curve84737a0 box84737a0 qs29 0 7=true := by decide +kernel
private theorem no84737a0 {u v:ℤ} : ¬ Parameters curve84737a0 u v := by
  apply misses (b:=box84737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84737a0
private def shape84737o0 : Shape 84737:=primeShape curve84737a0 (by
  constructor
  · change Nat.Prime 84737;norm_num
  · decide +kernel) no84737a0
theorem viaConic84737 : PowerfulEuclid.Cube.Primitive.SquareGoal 84737:=squareGoal (by decide +kernel) (clearNorm 84737 84737 (by norm_num) (by decide) (by decide) [shape84737o0] (by decide +kernel))
private def ws : Array ℕ:=#[61,109,3,31,5,3,11,67,3,5,0,3,23,0,3,0,7,3,0,5,3,83,29,3,5,53,3,0,11,3,7,0]
private def accepted : List ℕ:=[84401,84449,84481,84529,84673,84737]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5265+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5265 {b : ℕ} (lo : 84241≤b) (hi : b<84753) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5265,by omega⟩
  have eq : 16*(5265+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic84401
  · exact viaConic84449
  · exact viaConic84481
  · exact viaConic84529
  · exact viaConic84673
  · exact viaConic84737
#print axioms conicRange5265
end PrimeQuartic191889.AllSmall
