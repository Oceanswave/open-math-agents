import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve94033a0 : Chart := ⟨94033,25427844,13597199,582155444467739,117743631642,2935261163388354372,-115106014017288,-23280723805,-16187,9394467466739669346952,-376808,218688484413865529578445,246869,13,9⟩
private def box94033a0 := curve94033a0.asBox
private theorem pass94033a0 : window curve94033a0 box94033a0 qs29 0 10=true := by decide +kernel
private theorem no94033a0 {u v:ℤ} : ¬ Parameters curve94033a0 u v := by
  apply misses (b:=box94033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94033a0
private def shape94033o0 : Shape 94033:=primeShape curve94033a0 (by
  constructor
  · change Nat.Prime 94033;norm_num
  · decide +kernel) no94033a0
theorem viaConic94033 : PowerfulEuclid.Cube.Primitive.SquareGoal 94033:=squareGoal (by decide +kernel) (clearNorm 94033 94033 (by norm_num) (by decide) (by decide) [shape94033o0] (by decide +kernel))
private def curve94049a0 : Chart := ⟨94049,27435665,8897632,1249864933681,615029906560,4336104604466905,-391093858763,-192448330159,1667,-2261795122589666829,17338,-23524297441787428603,246838,21,10⟩
private def box94049a0 := curve94049a0.asBox
private theorem pass94049a0 : window curve94049a0 box94049a0 qs29 0 11=true := by decide +kernel
private theorem no94049a0 {u v:ℤ} : ¬ Parameters curve94049a0 u v := by
  apply misses (b:=box94049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94049a0
private def shape94049o0 : Shape 94049:=primeShape curve94049a0 (by
  constructor
  · change Nat.Prime 94049;norm_num
  · decide +kernel) no94049a0
theorem viaConic94049 : PowerfulEuclid.Cube.Primitive.SquareGoal 94049:=squareGoal (by decide +kernel) (clearNorm 94049 94049 (by norm_num) (by decide) (by decide) [shape94049o0] (by decide +kernel))
private def curve94097a0 : Chart := ⟨94097,28399943,5157632,78372582472648054914775932575431085550237264,41731647928899287351025580404064263024988591,302064957434589886586186720040702942374036935003,-11829013942678797141463671000442264535106751,-6298685453860011780968550765986942219843685,72045002417707937345,-3284646161911079046780454095338909042056885773423615722344866128321,44383650989320903264,-2023521187887994086981059552971028067306177094853896942367615781921,246743,19,10⟩
private def box94097a0 := curve94097a0.asBox
private theorem pass94097a0 : window curve94097a0 box94097a0 qs29 0 11=true := by decide +kernel
private theorem no94097a0 {u v:ℤ} : ¬ Parameters curve94097a0 u v := by
  apply misses (b:=box94097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94097a0
private def curve94097a1 : Chart := ⟨94097,28399943,5157632,3237513993506599061969321166111285231855781831282646886972343236213,1723903817882397304185302330009894498898373479642103915140846053059,12478082204114755556245201279590130556948646523123900238557097452875764,1308945849662296107256729856976577572650331898314841715792513534615,696984399807985344575062790663059570973784485915160705913615346222,1619282589763038977776252485376,8169218552983944521420144547805210000619999579054138460696393201911319979310365781363756631467378761,103009803820493435843467085132295,519680509028850492771397816097356593609748148003651734948514972509981548103716967914203543829268252996,246743,77,2⟩
private def box94097a1 := curve94097a1.asBox
private theorem pass94097a1 : window curve94097a1 box94097a1 qs29 0 3=true := by decide +kernel
private theorem no94097a1 {u v:ℤ} : ¬ Parameters curve94097a1 u v := by
  apply misses (b:=box94097a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94097a1
private def shape94097o0 : Shape 94097:=doubleShape curve94097a0 curve94097a1 73 1289 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94097a0 no94097a1
private def curve94097a2 : Chart := ⟨94097,26561392,11298247,38973776599755901037562151736308182461567082281,6641961177575060397477492113602357262933812296,182549753406821262593397546873726284331617655507536,19378901022501010336524216029132551076245428285,3302577257969080376603458126188890636991239681,-622597909144991410903,-56512635539021904486445829057635718564654721319337251468055221244682330,3665996168880842184531,332759076663019151966053278827359405550820464573101892066442657483695977,246743,20,7⟩
private def box94097a2 := curve94097a2.asBox
private theorem pass94097a2 : window curve94097a2 box94097a2 qs29 0 8=true := by decide +kernel
private theorem no94097a2 {u v:ℤ} : ¬ Parameters curve94097a2 u v := by
  apply misses (b:=box94097a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94097a2
private def curve94097a3 : Chart := ⟨94097,26561392,11298247,110865110575123622434614740230760288411519359895809825042006025710193,18893774856607312084598784201881727650967717763670539008438869630472,519282460223156235247865131323870032329514157050968502966880788031493184,-37529868464989020826977381738652379793385699854097150791954653164574,-6395888494560305410688706982348435009329552598164688034647596479839,-90090932475914981909311036814489,15836779996108889533569442186610956825263800870203819468642429275415925152471332543836145328075343677801,9402587065167124970075177176177,-1652848945537552441220862160115643708136259396905829063368768081526139425697066701306522711468828847384,246743,18,8⟩
private def box94097a3 := curve94097a3.asBox
private theorem pass94097a3 : window curve94097a3 box94097a3 qs29 0 9=true := by decide +kernel
private theorem no94097a3 {u v:ℤ} : ¬ Parameters curve94097a3 u v := by
  apply misses (b:=box94097a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94097a3
private def shape94097o1 : Shape 94097:=doubleShape curve94097a2 curve94097a3 73 1289 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94097a2 no94097a3
theorem viaConic94097 : PowerfulEuclid.Cube.Primitive.SquareGoal 94097:=squareGoal (by decide +kernel) (clearNorm 94097 73 (by norm_num) (by decide) (by decide) [shape94097o0,shape94097o1] (by decide +kernel))
private def curve94177a0 : Chart := ⟨94177,28740528,3044143,340544576700187761260155423884601750906351,180953337234804481988654678605242823556304,1420139790277027816389432168154694068726200444,97051201739378370271014467274754819320980,51569574261198606804017446047234517157071,-1632100316532549448,-660548778763371776929826827657159226178997288176874116695372657,7196541039305096457,2912606747686188573132338488602729124795934631828758062164365351,246586,56,3⟩
private def box94177a0 := curve94177a0.asBox
private theorem pass94177a0 : window curve94177a0 box94177a0 qs29 0 4=true := by decide +kernel
private theorem no94177a0 {u v:ℤ} : ¬ Parameters curve94177a0 u v := by
  apply misses (b:=box94177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94177a0
private def curve94177a1 : Chart := ⟨94177,28740528,3044143,53804086322711773135647622766181727305950824090179558002532983,28589587510971827054164030533738960434640554696747662177798416,224373926628951119206652797496569924423657281192437190494889554796,6104935712297535076496674661089074301382140158308473139233864,3243946802641116871270883497753797927480880086934352526347975,21115541368978542395579612249,537576707510305878799506139343187888881044474993865127343505729065787661391909594213000379356,117968532670386806592143817750,3003339307034602230183109336460505127014519791667257295693556402459555939814152046871054930751,246586,18,10⟩
private def box94177a1 := curve94177a1.asBox
private theorem pass94177a1 : window curve94177a1 box94177a1 qs29 0 11=true := by decide +kernel
private theorem no94177a1 {u v:ℤ} : ¬ Parameters curve94177a1 u v := by
  apply misses (b:=box94177a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94177a1
private def shape94177o0 : Shape 94177:=doubleShape curve94177a0 curve94177a1 41 2297 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94177a0 no94177a1
private def curve94177a2 : Chart := ⟨94177,20108168,20759247,886848783804342504399657273705581005673579041411,212432378169008280529542793152830379510911704204,2661909978745147293404634237447398518919249259319548,6683373553666318902725238406885650767792169025,1600909832797856352499920229059399119758575791,-4670933742963089028099,-93700785624296674051612131169516976329509404873694481141808528274631537,4382630541384679163096,87917308920822816402321576758328120955850053351426293381086881192172147,246586,30,7⟩
private def box94177a2 := curve94177a2.asBox
private theorem pass94177a2 : window curve94177a2 box94177a2 qs29 0 8=true := by decide +kernel
private theorem no94177a2 {u v:ℤ} : ¬ Parameters curve94177a2 u v := by
  apply misses (b:=box94177a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94177a2
private def curve94177a3 : Chart := ⟨94177,20108168,20759247,23746554545666771718874754112880355327086654000025266799698335164067,5688159185165401036048192537821859921348069325492508898189215423796,71276176570738279695918769048933336179616769431403076385906988439258784,11828989518804903457147438214390647832130089111173739497500769184162,2833471072749517926625422643630709337799026841783805003450131917059,12211986011803035947724814147934,433588479727200842451960790908393237249417433303737880206810168568763160535669112947061341740867115957,-58166932111687416229444534235565,-2065226052529532020643160629117785193650770354924760186095861919900975060718487421671256921156807949656,246586,18,12⟩
private def box94177a3 := curve94177a3.asBox
private theorem pass94177a3 : window curve94177a3 box94177a3 qs29 0 13=true := by decide +kernel
private theorem no94177a3 {u v:ℤ} : ¬ Parameters curve94177a3 u v := by
  apply misses (b:=box94177a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94177a3
private def shape94177o1 : Shape 94177:=doubleShape curve94177a2 curve94177a3 41 2297 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94177a2 no94177a3
theorem viaConic94177 : PowerfulEuclid.Cube.Primitive.SquareGoal 94177:=squareGoal (by decide +kernel) (clearNorm 94177 41 (by norm_num) (by decide) (by decide) [shape94177o0,shape94177o1] (by decide +kernel))
private def curve94273a0 : Chart := ⟨94273,28547064,4786111,22537810237,10836840924,93862516143396,-2170026718,-1043412563,1089,-9841775064037450,1696,-15327502762724991,246398,15,12⟩
private def box94273a0 := curve94273a0.asBox
private theorem pass94273a0 : window curve94273a0 box94273a0 qs29 0 13=true := by decide +kernel
private theorem no94273a0 {u v:ℤ} : ¬ Parameters curve94273a0 u v := by
  apply misses (b:=box94273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94273a0
private def shape94273o0 : Shape 94273:=primeShape curve94273a0 (by
  constructor
  · change Nat.Prime 94273;norm_num
  · decide +kernel) no94273a0
theorem viaConic94273 : PowerfulEuclid.Cube.Primitive.SquareGoal 94273:=squareGoal (by decide +kernel) (clearNorm 94273 94273 (by norm_num) (by decide) (by decide) [shape94273o0] (by decide +kernel))
private def curve94321a0 : Chart := ⟨94321,27186785,10000044,881522391717,6079995904,4584556175200789,325177133366,2242796845,-5961,-10080987359806685585,-12434,-21027847145082423849,246304,11,10⟩
private def box94321a0 := curve94321a0.asBox
private theorem pass94321a0 : window curve94321a0 box94321a0 qs29 0 11=true := by decide +kernel
private theorem no94321a0 {u v:ℤ} : ¬ Parameters curve94321a0 u v := by
  apply misses (b:=box94321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94321a0
private def shape94321o0 : Shape 94321:=primeShape curve94321a0 (by
  constructor
  · change Nat.Prime 94321;norm_num
  · decide +kernel) no94321a0
theorem viaConic94321 : PowerfulEuclid.Cube.Primitive.SquareGoal 94321:=squareGoal (by decide +kernel) (clearNorm 94321 94321 (by norm_num) (by decide) (by decide) [shape94321o0] (by decide +kernel))
private def curve94433a0 : Chart := ⟨94433,28814929,3437264,53272144077761,1098842112000,285196932270334153,-5918794552921,-122086708159,-70958,2248429655741355088719,-62831,1990911295412569147655,246085,13,7⟩
private def box94433a0 := curve94433a0.asBox
private theorem pass94433a0 : window curve94433a0 box94433a0 qs29 0 8=true := by decide +kernel
private theorem no94433a0 {u v:ℤ} : ¬ Parameters curve94433a0 u v := by
  apply misses (b:=box94433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94433a0
private def shape94433o0 : Shape 94433:=primeShape curve94433a0 (by
  constructor
  · change Nat.Prime 94433;norm_num
  · decide +kernel) no94433a0
theorem viaConic94433 : PowerfulEuclid.Cube.Primitive.SquareGoal 94433:=squareGoal (by decide +kernel) (clearNorm 94433 94433 (by norm_num) (by decide) (by decide) [shape94433o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,23,3,0,0,3,13,0,3,7,5,3,0,11,3,5,7,3,0,13,3,0,29,3,11,5,3,263,0,3,5]
private def accepted : List ℕ:=[94033,94049,94097,94177,94273,94321,94433]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5873+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5873 {b : ℕ} (lo : 93969≤b) (hi : b<94481) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5873,by omega⟩
  have eq : 16*(5873+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic94033
  · exact viaConic94049
  · exact viaConic94097
  · exact viaConic94177
  · exact viaConic94273
  · exact viaConic94321
  · exact viaConic94433
#print axioms conicRange5873
end PrimeQuartic191889.AllSmall
