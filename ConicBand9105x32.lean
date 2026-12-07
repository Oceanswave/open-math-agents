import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve145681a0 : Chart := ⟨145681,32494996,45120465,3770451025065230,30634915689,21492980677502510072,576907720998001,4687375403,238454,784177374314672497386185,-453953,-1492865171489127983619276,177777,9,9⟩
private def box145681a0 := curve145681a0.asBox
private theorem pass145681a0 : window curve145681a0 box145681a0 qs29 0 10=true := by decide +kernel
private theorem no145681a0 {u v:ℤ} : ¬ Parameters curve145681a0 u v := by
  apply misses (b:=box145681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145681a0
private def shape145681o0 : Shape 145681:=primeShape curve145681a0 (by
  constructor
  · change Nat.Prime 145681;norm_num
  · decide +kernel) no145681a0
theorem viaConic145681 : PowerfulEuclid.Cube.Primitive.SquareGoal 145681:=squareGoal (by decide +kernel) (clearNorm 145681 145681 (by norm_num) (by decide) (by decide) [shape145681o0] (by decide +kernel))
private def curve145777a0 : Chart := ⟨145777,51717897,20570768,58136297010295519,318832631428311,417168794547612500316,19868934998955896,108965743522903,-1121399,-159881863668340095859106496,-1837058,-261915925292276450949874631,177689,18,3⟩
private def box145777a0 := curve145777a0.asBox
private theorem pass145777a0 : window curve145777a0 box145777a0 qs29 0 4=true := by decide +kernel
private theorem no145777a0 {u v:ℤ} : ¬ Parameters curve145777a0 u v := by
  apply misses (b:=box145777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145777a0
private def shape145777o0 : Shape 145777:=primeShape curve145777a0 (by
  constructor
  · change Nat.Prime 145777;norm_num
  · decide +kernel) no145777a0
theorem viaConic145777 : PowerfulEuclid.Cube.Primitive.SquareGoal 145777:=squareGoal (by decide +kernel) (clearNorm 145777 145777 (by norm_num) (by decide) (by decide) [shape145777o0] (by decide +kernel))
private def curve145921a0 : Chart := ⟨145921,54149356,13226265,2993781662471846860267625422780120247747613903023,1567961743987093788293422103745050630162808404700,15100590187808375708822359167163114346072559377423482,-694824785496703469922883510520457355228350573814,-363907193396777863133782786646135770675422925513,8568608169963642931443,-30030280115612110220529476416662380089867070338695495160261691639145516778,12680319748817577794642,-44440537653168913919528941510927569630269561146303989129046542211998200439,177557,16,6⟩
private def box145921a0 := curve145921a0.asBox
private theorem pass145921a0 : window curve145921a0 box145921a0 qs29 0 7=true := by decide +kernel
private theorem no145921a0 {u v:ℤ} : ¬ Parameters curve145921a0 u v := by
  apply misses (b:=box145921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145921a0
private def curve145921a1 : Chart := ⟨145921,54149356,13226265,180255387696725888187657311128177170920636327578757944851556884291572745898,94406868610007027260634416732133994249744380416427809705523168531616852225,909205495134657484764387249609612708815388083080775006697445694732527492889732,-52333845225238201380855626744084114229962659764992137738320155884910085065,-27409302507773239880775730884540907955540347312860033598051662638150424788,-87488920292606029526693724058306556,23094549774070524529651675051976437763716501749064127883455022266471610918348246621608696919395715861743776248337,-37423265505859218034576259014388923,9878661949910528184989876829871065045240590471260621604020337603327226267707528712361924919731768916172611734117,177557,14,7⟩
private def box145921a1 := curve145921a1.asBox
private theorem pass145921a1 : window curve145921a1 box145921a1 qs29 0 8=true := by decide +kernel
private theorem no145921a1 {u v:ℤ} : ¬ Parameters curve145921a1 u v := by
  apply misses (b:=box145921a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145921a1
private def shape145921o0 : Shape 145921:=doubleShape curve145921a0 curve145921a1 337 433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no145921a0 no145921a1
private def curve145921a2 : Chart := ⟨145921,53138060,16835481,1259965816253425813603082736072051377148749739609,570666053948493660086379410477263197355042218470,6545410138600516020856003881741690740036502764705860,252258679149061497583539375558350721720432152476,114253468742757782153836355573961286679642124369,-6046453265656579376841,-7923643364560017763979924117867077382788425582723869084916207618955862911,-9836337438902242235015,-12890140129259335415539827001778614767018230364604945837503795201986838826,177557,13,7⟩
private def box145921a2 := curve145921a2.asBox
private theorem pass145921a2 : window curve145921a2 box145921a2 qs29 0 8=true := by decide +kernel
private theorem no145921a2 {u v:ℤ} : ¬ Parameters curve145921a2 u v := by
  apply misses (b:=box145921a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145921a2
private def curve145921a3 : Chart := ⟨145921,53138060,16835481,1377855176859285745519674319936356650193259654455445529512051862226445609397,624060721765358859732893123443487368396963276684186439658515351358906461860,7157834861707070237059802613069519686403087419096330204092520632441580557231950,44221023231721703651572802836402390105519604800354149927986717232810018437,20028667844537385247259048703286513672366063531566933639688523849877713793,-156188049938159515027594794138474587,-35880186552640559831066161409365845195721789192579626830487031385397889796389091676050404078167757722352681989455,-115572673859153464559452194831988684,-26549848724635250998452102561128285376830716954653982234479721607171025640240155182836203835971588624948267902537,177557,23,4⟩
private def box145921a3 := curve145921a3.asBox
private theorem pass145921a3 : window curve145921a3 box145921a3 qs29 0 5=true := by decide +kernel
private theorem no145921a3 {u v:ℤ} : ¬ Parameters curve145921a3 u v := by
  apply misses (b:=box145921a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145921a3
private def shape145921o1 : Shape 145921:=doubleShape curve145921a2 curve145921a3 337 433 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no145921a2 no145921a3
theorem viaConic145921 : PowerfulEuclid.Cube.Primitive.SquareGoal 145921:=squareGoal (by decide +kernel) (clearNorm 145921 337 (by norm_num) (by decide) (by decide) [shape145921o0,shape145921o1] (by decide +kernel))
private def curve145969a0 : Chart := ⟨145969,55495260,5516353,351374556316718619,36114668412771956,2576681553735159210546,95260121629128826,9790941443396203,3172032,2215843733929927981884502615,-4154215,-2901954102968606801969314632,177514,15,3⟩
private def box145969a0 := curve145969a0.asBox
private theorem pass145969a0 : window curve145969a0 box145969a0 qs29 0 4=true := by decide +kernel
private theorem no145969a0 {u v:ℤ} : ¬ Parameters curve145969a0 u v := by
  apply misses (b:=box145969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass145969a0
private def shape145969o0 : Shape 145969:=primeShape curve145969a0 (by
  constructor
  · change Nat.Prime 145969;norm_num
  · decide +kernel) no145969a0
theorem viaConic145969 : PowerfulEuclid.Cube.Primitive.SquareGoal 145969:=squareGoal (by decide +kernel) (clearNorm 145969 145969 (by norm_num) (by decide) (by decide) [shape145969o0] (by decide +kernel))
private def curve146033a0 : Chart := ⟨146033,38123696,40753289,5301561760,817276733,26323112216596,-2401346997,-370186205,-176,2098461465296777,-1095,13055768775568016,177455,18,5⟩
private def box146033a0 := curve146033a0.asBox
private theorem pass146033a0 : window curve146033a0 box146033a0 qs29 0 6=true := by decide +kernel
private theorem no146033a0 {u v:ℤ} : ¬ Parameters curve146033a0 u v := by
  apply misses (b:=box146033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146033a0
private def shape146033o0 : Shape 146033:=primeShape curve146033a0 (by
  constructor
  · change Nat.Prime 146033;norm_num
  · decide +kernel) no146033a0
theorem viaConic146033 : PowerfulEuclid.Cube.Primitive.SquareGoal 146033:=squareGoal (by decide +kernel) (clearNorm 146033 146033 (by norm_num) (by decide) (by decide) [shape146033o0] (by decide +kernel))
private def curve146161a0 : Chart := ⟨146161,39173409,39848300,6459309047290789,31887631874736,40223926244055995595,2881545521756816,14225308334893,-258558,-4639614107093713731243911,-420475,-7545083662776743636417297,177339,29,2⟩
private def box146161a0 := curve146161a0.asBox
private theorem pass146161a0 : window curve146161a0 box146161a0 qs29 0 3=true := by decide +kernel
private theorem no146161a0 {u v:ℤ} : ¬ Parameters curve146161a0 u v := by
  apply misses (b:=box146161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass146161a0
private def shape146161o0 : Shape 146161:=primeShape curve146161a0 (by
  constructor
  · change Nat.Prime 146161;norm_num
  · decide +kernel) no146161a0
theorem viaConic146161 : PowerfulEuclid.Cube.Primitive.SquareGoal 146161:=squareGoal (by decide +kernel) (clearNorm 146161 146161 (by norm_num) (by decide) (by decide) [shape146161o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,53,3,61,5,3,0,31,3,5,29,3,7,23,3,0,11,3,0,5,3,151,0,3,5,13,3,11,19,3,0,127]
private def accepted : List ℕ:=[145681,145777,145921,145969,146033,146161]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9105+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9105 {b : ℕ} (lo : 145681≤b) (hi : b<146193) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9105,by omega⟩
  have eq : 16*(9105+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic145681
  · exact viaConic145777
  · exact viaConic145921
  · exact viaConic145969
  · exact viaConic146033
  · exact viaConic146161
#print axioms conicRange9105
end PrimeQuartic191889.AllSmall
