import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve76049a0 : Chart := ⟨76049,18814700,9264593,116755237409717066657239948898492463273,45430047524366020520216974846366342900,345491046916624047215330981794298644594990,2063043605024368337916508275959979617,802740597342112647447910223266803437,91111090511599710,556211646660587494942515893922864071463489710899754700541,-45351708505766011,-276861448208125359590081868520901693247419012824341037545,289473,23,12⟩
private def box76049a0 := curve76049a0.asBox
private theorem pass76049a0 : window curve76049a0 box76049a0 qs29 0 13=true := by decide +kernel
private theorem no76049a0 {u v:ℤ} : ¬ Parameters curve76049a0 u v := by
  apply misses (b:=box76049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76049a0
private def curve76049a1 : Chart := ⟨76049,18814700,9264593,5811966137982137593055537962274128614861368967138580562992301,2261465127529770494404254937162779581092147580062226109012550,17198220055936448801909146105396084031643535680484236233445493480,-928520362864627866257640212968516111990836322953223223086244,-361291922727664380694090360832689718239175963599561626004499,-25960178171811742699005120215,71327914713438937733022411071881759604049067090952351101117261945762234979817739680639733096,11519174102011925155795585269,-31649962588073391899429600835889418239607070100141457453761484309663341131452119540638231455,289473,20,15⟩
private def box76049a1 := curve76049a1.asBox
private theorem pass76049a1 : window curve76049a1 box76049a1 qs29 0 16=true := by decide +kernel
private theorem no76049a1 {u v:ℤ} : ¬ Parameters curve76049a1 u v := by
  apply misses (b:=box76049a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76049a1
private def shape76049o0 : Shape 76049:=doubleShape curve76049a0 curve76049a1 113 673 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no76049a0 no76049a1
private def shape76049o1 : Shape 76049:=badShape 76049 113 13731055 15851932 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic76049 : PowerfulEuclid.Cube.Primitive.SquareGoal 76049:=squareGoal (by decide +kernel) (clearNorm 76049 113 (by norm_num) (by decide) (by decide) [shape76049o0,shape76049o1] (by decide +kernel))
private def curve76081a0 : Chart := ⟨76081,17755740,11185471,12563815451249,238133001330,52295280486544260,2696317301840,51105664049,50732,569369147844653732761,19663,220679365175223258442,289381,15,14⟩
private def box76081a0 := curve76081a0.asBox
private theorem pass76081a0 : window curve76081a0 box76081a0 qs29 0 15=true := by decide +kernel
private theorem no76081a0 {u v:ℤ} : ¬ Parameters curve76081a0 u v := by
  apply misses (b:=box76081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76081a0
private def shape76081o0 : Shape 76081:=primeShape curve76081a0 (by
  constructor
  · change Nat.Prime 76081;norm_num
  · decide +kernel) no76081a0
theorem viaConic76081 : PowerfulEuclid.Cube.Primitive.SquareGoal 76081:=squareGoal (by decide +kernel) (clearNorm 76081 76081 (by norm_num) (by decide) (by decide) [shape76081o0] (by decide +kernel))
private def curve76129a0 : Chart := ⟨76129,19036017,8879480,5132604005863,218001930993,21924921338942160,286306743357,12160576354,-2624,-3209191942140632119,58169,71141572439930804013,289244,24,7⟩
private def box76129a0 := curve76129a0.asBox
private theorem pass76129a0 : window curve76129a0 box76129a0 qs29 0 8=true := by decide +kernel
private theorem no76129a0 {u v:ℤ} : ¬ Parameters curve76129a0 u v := by
  apply misses (b:=box76129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76129a0
private def shape76129o0 : Shape 76129:=primeShape curve76129a0 (by
  constructor
  · change Nat.Prime 76129;norm_num
  · decide +kernel) no76129a0
theorem viaConic76129 : PowerfulEuclid.Cube.Primitive.SquareGoal 76129:=squareGoal (by decide +kernel) (clearNorm 76129 76129 (by norm_num) (by decide) (by decide) [shape76129o0] (by decide +kernel))
private def curve76177a0 : Chart := ⟨76177,21023748,228527,21979600186366823494197642453396102457479616011,18304601600903500761736757954225490750853209088,54116192518574268887519900541691941738759578544918,10742410456264985456789401384573436266705734515,8946274817013127586197086140552682459022754211,-493405609024718509925,-13050082866197236891703673886787180892003002571379572277134606858093013,-2746923857801807473627,-72653377496671100117416209835335633529302020830251756480859081558588158,289108,42,10⟩
private def box76177a0 := curve76177a0.asBox
private theorem pass76177a0 : window curve76177a0 box76177a0 qs29 0 11=true := by decide +kernel
private theorem no76177a0 {u v:ℤ} : ¬ Parameters curve76177a0 u v := by
  apply misses (b:=box76177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76177a0
private def curve76177a1 : Chart := ⟨76177,21023748,228527,46975145141477521040075104880673057946828643466273556206875967787,39120880704178013275329261802562533515078471804223709716674931712,115657972735599232997528851564533478866764819244032676215898095282518,8583715421771476551279297369011105699363983501383481702367775747,7148514517674844446560610340130174437654208574574428873561899395,841274796581237521847010766027,17779544654196494501012460269591281652390317869263613853763743449950369435053127213072141492492441,-2171088132582206735813020213393,-45883887831072008733843585475789574245447384816204939077637047083051999789740916036817441126920382,289108,25,17⟩
private def box76177a1 := curve76177a1.asBox
private theorem pass76177a1 : window curve76177a1 box76177a1 qs29 0 18=true := by decide +kernel
private theorem no76177a1 {u v:ℤ} : ¬ Parameters curve76177a1 u v := by
  apply misses (b:=box76177a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76177a1
private def shape76177o0 : Shape 76177:=doubleShape curve76177a0 curve76177a1 17 4481 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no76177a0 no76177a1
private def shape76177o1 : Shape 76177:=badShape 76177 17 2345572 20893743 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic76177 : PowerfulEuclid.Cube.Primitive.SquareGoal 76177:=squareGoal (by decide +kernel) (clearNorm 76177 17 (by norm_num) (by decide) (by decide) [shape76177o0,shape76177o1] (by decide +kernel))
private def shape76273o0 : Shape 76273:=badShape 76273 89 6349644 20084959 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve76273a0 : Chart := ⟨76273,10397116,18320031,1204605669102163115766364364078142030750105726416,271884778115542700760355532081932276309288277775,1522594261538625716699145176256372146285411618891014,108653015464801877383423721562007533473156931489,24523461709465767790039438806218416601931425411,7183079333934310514607,986487832285299673293673844488282432912841306863519541316361230180354866,-450600463669188092765,-61883191590520913897623783786824069667284233024189400208430225256924327,288835,28,20⟩
private def box76273a0 := curve76273a0.asBox
private theorem pass76273a0 : window curve76273a0 box76273a0 qs29 0 21=true := by decide +kernel
private theorem no76273a0 {u v:ℤ} : ¬ Parameters curve76273a0 u v := by
  apply misses (b:=box76273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76273a0
private def curve76273a1 : Chart := ⟨76273,10397116,18320031,210897094381403494760381336327964543659203984222129087934544843693627154,47600398355951535266948455071691200400499692295771249208026903467494675,266569146996984804924410315793352908778999711344700677260785959075730979216,91369643667345659996232498269703037344580170033781465986384717112681091,20622528958798708453972590592841889970780144049675030696768062006409269,47102752317549839525662078685395,5439857231229581145453321806750087039342335166133885291969855333198924230548986499764954570265425899843591,-3770621708359595025670338690703766,-435465928363783163427223475485705286060168687335759943900648533764486646693841940926232399637797982390116579,288835,25,22⟩
private def box76273a1 := curve76273a1.asBox
private theorem pass76273a1 : window curve76273a1 box76273a1 qs29 0 23=true := by decide +kernel
private theorem no76273a1 {u v:ℤ} : ¬ Parameters curve76273a1 u v := by
  apply misses (b:=box76273a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76273a1
private def shape76273o1 : Shape 76273:=doubleShape curve76273a0 curve76273a1 89 857 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no76273a0 no76273a1
theorem viaConic76273 : PowerfulEuclid.Cube.Primitive.SquareGoal 76273:=squareGoal (by decide +kernel) (clearNorm 76273 89 (by norm_num) (by decide) (by decide) [shape76273o0,shape76273o1] (by decide +kernel))
private def curve76289a0 : Chart := ⟨76289,19590937,7758740,1550420317,671286393,4702590805460,734886559,318184264,420,936175635572509,229,510438620347868,288789,17,16⟩
private def box76289a0 := curve76289a0.asBox
private theorem pass76289a0 : window curve76289a0 box76289a0 qs29 0 17=true := by decide +kernel
private theorem no76289a0 {u v:ℤ} : ¬ Parameters curve76289a0 u v := by
  apply misses (b:=box76289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76289a0
private def shape76289o0 : Shape 76289:=primeShape curve76289a0 (by
  constructor
  · change Nat.Prime 76289;norm_num
  · decide +kernel) no76289a0
theorem viaConic76289 : PowerfulEuclid.Cube.Primitive.SquareGoal 76289:=squareGoal (by decide +kernel) (clearNorm 76289 76289 (by norm_num) (by decide) (by decide) [shape76289o0] (by decide +kernel))
private def curve76369a0 : Chart := ⟨76369,21102247,310320,719753864,96190821,3270123132935,-353725229,-47273272,-103,165532533449143,-623,1001230760571030,288562,20,7⟩
private def box76369a0 := curve76369a0.asBox
private theorem pass76369a0 : window curve76369a0 box76369a0 qs29 0 8=true := by decide +kernel
private theorem no76369a0 {u v:ℤ} : ¬ Parameters curve76369a0 u v := by
  apply misses (b:=box76369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76369a0
private def shape76369o0 : Shape 76369:=primeShape curve76369a0 (by
  constructor
  · change Nat.Prime 76369;norm_num
  · decide +kernel) no76369a0
theorem viaConic76369 : PowerfulEuclid.Cube.Primitive.SquareGoal 76369:=squareGoal (by decide +kernel) (clearNorm 76369 76369 (by norm_num) (by decide) (by decide) [shape76369o0] (by decide +kernel))
private def curve76481a0 : Chart := ⟨76481,15952129,13888600,127902071,729,510839825660,60880684,347,40,9726278161867,-203,-49360861671475,288245,18,11⟩
private def box76481a0 := curve76481a0.asBox
private theorem pass76481a0 : window curve76481a0 box76481a0 qs29 0 12=true := by decide +kernel
private theorem no76481a0 {u v:ℤ} : ¬ Parameters curve76481a0 u v := by
  apply misses (b:=box76481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass76481a0
private def shape76481o0 : Shape 76481:=primeShape curve76481a0 (by
  constructor
  · change Nat.Prime 76481;norm_num
  · decide +kernel) no76481a0
theorem viaConic76481 : PowerfulEuclid.Cube.Primitive.SquareGoal 76481:=squareGoal (by decide +kernel) (clearNorm 76481 76481 (by norm_num) (by decide) (by decide) [shape76481o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,7,3,0,5,3,0,13,3,5,11,3,0,0,3,7,23,3,0,5,3,11,7,3,5,0,3,19,103,3]
private def accepted : List ℕ:=[76049,76081,76129,76177,76273,76289,76369,76481]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4753+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4753 {b : ℕ} (lo : 76049≤b) (hi : b<76561) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4753,by omega⟩
  have eq : 16*(4753+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic76049
  · exact viaConic76081
  · exact viaConic76129
  · exact viaConic76177
  · exact viaConic76273
  · exact viaConic76289
  · exact viaConic76369
  · exact viaConic76481
#print axioms conicRange4753
end PrimeQuartic191889.AllSmall
