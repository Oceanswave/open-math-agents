import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape84817o0 : Shape 84817:=badShape 84817 89 3978908 24378993 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve84817a0 : Chart := ⟨84817,8973612,23013937,76593995417558824303412528861538745216328933,4782058220969230765202733809219786751279726,188628719782889325990100088962821618196399828692,9366275875364841707887567951369165690033529,584772687538719238088676986608991480578835,53256394259756604841,1228433912492267453266057538377751873214494994595445786740414410170,85112547647159675272,1963241059813776735852837621409225777971105296529478127812104775401,266726,24,11⟩
private def box84817a0 := curve84817a0.asBox
private theorem pass84817a0 : window curve84817a0 box84817a0 qs29 0 12=true := by decide +kernel
private theorem no84817a0 {u v:ℤ} : ¬ Parameters curve84817a0 u v := by
  apply misses (b:=box84817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84817a0
private def curve84817a1 : Chart := ⟨84817,8973612,23013937,1704381425863280900170407089728338854954480586943496207309168506909,106411098739317986893592427484460264916334932447190025174751949926,4197395430668775760272561055883208867521643340012157157445691364190512,702976118706212589589670515906495931177132000802991462013628251133,43889507386024426164797862422498515501280632339244998904839148251,-2404194902711602328176354715929,-4162203751548882501525812292371030693693457847199841182370236577180295908723586266869252508230139859,-6091719792291717135500006498127,-10546141223519034688421324379881359193053776829867291487886916115010113786609297880694782158059335548,266726,89,3⟩
private def box84817a1 := curve84817a1.asBox
private theorem pass84817a1 : window curve84817a1 box84817a1 qs29 0 4=true := by decide +kernel
private theorem no84817a1 {u v:ℤ} : ¬ Parameters curve84817a1 u v := by
  apply misses (b:=box84817a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84817a1
private def shape84817o1 : Shape 84817:=doubleShape curve84817a0 curve84817a1 89 953 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no84817a0 no84817a1
theorem viaConic84817 : PowerfulEuclid.Cube.Primitive.SquareGoal 84817:=squareGoal (by decide +kernel) (clearNorm 84817 89 (by norm_num) (by decide) (by decide) [shape84817o0,shape84817o1] (by decide +kernel))
private def curve84881a0 : Chart := ⟨84881,20765329,13429460,231058750693003825600765421950892758449089,55462616700776260246027484174022993541800,836986137054021319944671192357443269382883753,-44038488939801973834927437366684210758118,-10570860548773698363627083278680833327791,-5388192423474201785,859550406091657703966919710904388047109070645220143446005450602,-474364012296049872,75672831881055036317406295971986344734680349364764219324510377,266575,15,13⟩
private def box84881a0 := curve84881a0.asBox
private theorem pass84881a0 : window curve84881a0 box84881a0 qs29 0 14=true := by decide +kernel
private theorem no84881a0 {u v:ℤ} : ¬ Parameters curve84881a0 u v := by
  apply misses (b:=box84881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84881a0
private def curve84881a1 : Chart := ⟨84881,20765329,13429460,430611399737141027833353282993680181352290074463149749153,103362607694930112237442353851266403865262323638873949000,1559844719138939340695075337866069036840460058239806516611831,52893881739247596422556964954420469473260757222304883768,12696481214880193512585226372835763388000733504906358817,-5700439554399982673525300,-1092218752851121127489534845701772987851646230931407494523466427454200930370777832169,-271830757914985228682974529,-52083466294684914334323129513753554419130695815606845351307953328536410616065552054578,266575,15,13⟩
private def box84881a1 := curve84881a1.asBox
private theorem pass84881a1 : window curve84881a1 box84881a1 qs29 0 14=true := by decide +kernel
private theorem no84881a1 {u v:ℤ} : ¬ Parameters curve84881a1 u v := by
  apply misses (b:=box84881a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84881a1
private def shape84881o0 : Shape 84881:=doubleShape curve84881a0 curve84881a1 17 4993 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no84881a0 no84881a1
private def shape84881o1 : Shape 84881:=badShape 84881 17 15453295 19306604 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic84881 : PowerfulEuclid.Cube.Primitive.SquareGoal 84881:=squareGoal (by decide +kernel) (clearNorm 84881 17 (by norm_num) (by decide) (by decide) [shape84881o0,shape84881o1] (by decide +kernel))
private def curve84913a0 : Chart := ⟨84913,24648759,2163304,905102076650356880200,90753874276935817089,4431037833770740449347331,-21810149574094392609,-2186886566136073076,339890141,-36291515832204430345427443136255,-317839790,33937106080666021372065293257989,266500,12,10⟩
private def box84913a0 := curve84913a0.asBox
private theorem pass84913a0 : window curve84913a0 box84913a0 qs29 0 11=true := by decide +kernel
private theorem no84913a0 {u v:ℤ} : ¬ Parameters curve84913a0 u v := by
  apply misses (b:=box84913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84913a0
private def shape84913o0 : Shape 84913:=primeShape curve84913a0 (by
  constructor
  · change Nat.Prime 84913;norm_num
  · decide +kernel) no84913a0
theorem viaConic84913 : PowerfulEuclid.Cube.Primitive.SquareGoal 84913:=squareGoal (by decide +kernel) (clearNorm 84913 84913 (by norm_num) (by decide) (by decide) [shape84913o0] (by decide +kernel))
private def curve84961a0 : Chart := ⟨84961,18519759,16440760,280,9,1169439,31,1,0,1,1,129459,266387,61,2⟩
private def box84961a0 := curve84961a0.asBox
private theorem pass84961a0 : window curve84961a0 box84961a0 qs29 0 3=true := by decide +kernel
private theorem no84961a0 {u v:ℤ} : ¬ Parameters curve84961a0 u v := by
  apply misses (b:=box84961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84961a0
private def shape84961o0 : Shape 84961:=primeShape curve84961a0 (by
  constructor
  · change Nat.Prime 84961;norm_num
  · decide +kernel) no84961a0
theorem viaConic84961 : PowerfulEuclid.Cube.Primitive.SquareGoal 84961:=squareGoal (by decide +kernel) (clearNorm 84961 84961 (by norm_num) (by decide) (by decide) [shape84961o0] (by decide +kernel))
private def curve84977a0 : Chart := ⟨84977,24164908,5448287,80907870446,30794666589,328816810477652,8320855407,3167033894,-1382,-46734678594866307,-4033,-136382748750431126,266349,17,10⟩
private def box84977a0 := curve84977a0.asBox
private theorem pass84977a0 : window curve84977a0 box84977a0 qs29 0 11=true := by decide +kernel
private theorem no84977a0 {u v:ℤ} : ¬ Parameters curve84977a0 u v := by
  apply misses (b:=box84977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass84977a0
private def shape84977o0 : Shape 84977:=primeShape curve84977a0 (by
  constructor
  · change Nat.Prime 84977;norm_num
  · decide +kernel) no84977a0
theorem viaConic84977 : PowerfulEuclid.Cube.Primitive.SquareGoal 84977:=squareGoal (by decide +kernel) (clearNorm 84977 84977 (by norm_num) (by decide) (by decide) [shape84977o0] (by decide +kernel))
private def curve85009a0 : Chart := ⟨85009,11127248,22147335,1051244978092317,3209015892818,3485306138612239550,-314807872474148,-960978161139,101263,-105689871765134059900109,-452929,472729505630984709286674,266274,18,12⟩
private def box85009a0 := curve85009a0.asBox
private theorem pass85009a0 : window curve85009a0 box85009a0 qs29 0 13=true := by decide +kernel
private theorem no85009a0 {u v:ℤ} : ¬ Parameters curve85009a0 u v := by
  apply misses (b:=box85009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85009a0
private def shape85009o0 : Shape 85009:=primeShape curve85009a0 (by
  constructor
  · change Nat.Prime 85009;norm_num
  · decide +kernel) no85009a0
theorem viaConic85009 : PowerfulEuclid.Cube.Primitive.SquareGoal 85009:=squareGoal (by decide +kernel) (clearNorm 85009 85009 (by norm_num) (by decide) (by decide) [shape85009o0] (by decide +kernel))
private def curve85073a0 : Chart := ⟨85073,12555569,21402484,995352937865620814253943814437044422491298051,234494292290217680152958124447348589727747120,1325847335665996912113965483526967870443654204203,-12362948130898140558756550633728824179741038,-2912575692791111720075853987132668836173109,-32153576741682889478,529502183452011551027154708060371094314967026039406637382591162779,628878132983001782139,-10356308015588296384405233038433568714597799806043133855962501930260,266124,67,7⟩
private def box85073a0 := curve85073a0.asBox
private theorem pass85073a0 : window curve85073a0 box85073a0 qs29 0 8=true := by decide +kernel
private theorem no85073a0 {u v:ℤ} : ¬ Parameters curve85073a0 u v := by
  apply misses (b:=box85073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85073a0
private def curve85073a1 : Chart := ⟨85073,12555569,21402484,227422064033820622680166510616845070422145451817436710825676066874247531,53578156981329093013185359325848627511927138564101492996014369759108240,302934694016657368975251681806024188863227360224370507794936772752972905683,103138968777573336195839359873034689828135272367757451588566267907406611,24298415738744841584616452165660524989197303181960344401782278603817811,516199316015119188135351211641481,70918024147349983614853168532842857352525253979585734061410947631661844746209584192194679626508294190049577,-11674704236114690834784042325537930,-1603928814399476437456059745145028380127912121052139300749031875090907615931668328453817365321651518213359889,266124,110,4⟩
private def box85073a1 := curve85073a1.asBox
private theorem pass85073a1 : window curve85073a1 box85073a1 qs29 0 5=true := by decide +kernel
private theorem no85073a1 {u v:ℤ} : ¬ Parameters curve85073a1 u v := by
  apply misses (b:=box85073a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85073a1
private def shape85073o0 : Shape 85073:=doubleShape curve85073a0 curve85073a1 241 353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no85073a0 no85073a1
private def shape85073o1 : Shape 85073:=badShape 85073 241 12708956 21311759 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic85073 : PowerfulEuclid.Cube.Primitive.SquareGoal 85073:=squareGoal (by decide +kernel) (clearNorm 85073 241 (by norm_num) (by decide) (by decide) [shape85073o0,shape85073o1] (by decide +kernel))
private def curve85121a0 : Chart := ⟨85121,22750369,9958520,2117870908849,34007472000,10029116684062337,-278860966374,-4477778351,3060,-4040846505635424839,-58681,77490494704964825156,266011,41,3⟩
private def box85121a0 := curve85121a0.asBox
private theorem pass85121a0 : window curve85121a0 box85121a0 qs29 0 4=true := by decide +kernel
private theorem no85121a0 {u v:ℤ} : ¬ Parameters curve85121a0 u v := by
  apply misses (b:=box85121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85121a0
private def shape85121o0 : Shape 85121:=primeShape curve85121a0 (by
  constructor
  · change Nat.Prime 85121;norm_num
  · decide +kernel) no85121a0
theorem viaConic85121 : PowerfulEuclid.Cube.Primitive.SquareGoal 85121:=squareGoal (by decide +kernel) (clearNorm 85121 85121 (by norm_num) (by decide) (by decide) [shape85121o0] (by decide +kernel))
private def shape85153o0 : Shape 85153:=badShape 85153 17 9317816 23035311 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve85153a0 : Chart := ⟨85153,11591281,21979296,1026942671514721683058816448131601559095549195,19364748623924278691874416593134262228373844,3368347776254582485566570392153736401032802604443,152818270571187298655830980092040037817004626,2881648096664434521331023398504045513582171,-13790342470679990161,-6912275787832484465116747135077178088378042957447550805109518620851,3005384529665467809382,1506419928417381903627929964650063500409317838593311276628021112637603,265936,127,1⟩
private def box85153a0 := curve85153a0.asBox
private theorem pass85153a0 : window curve85153a0 box85153a0 qs29 0 2=true := by decide +kernel
private theorem no85153a0 {u v:ℤ} : ¬ Parameters curve85153a0 u v := by
  apply misses (b:=box85153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85153a0
private def curve85153a1 : Chart := ⟨85153,11591281,21979296,493087672675754695725103497632341639352351849360647221652843,9298005712235226047561462791135585436772332246324610190260,1617315953324103731826588447247969079145507863213434423775537797,-101702901315099450623142480440297072197547478108431571278696,-1917780974420185212838215776675940679235938279366512298013,-1857525942324245894724290049,619639301248501449979791381197779747898199860158665083168474057561979197768058693196562935,11519042188449704009588505209,-3842558044584795296048707387187667058651318924331247172237025271618054975294009653653070784,265936,60,3⟩
private def box85153a1 := curve85153a1.asBox
private theorem pass85153a1 : window curve85153a1 box85153a1 qs29 0 4=true := by decide +kernel
private theorem no85153a1 {u v:ℤ} : ¬ Parameters curve85153a1 u v := by
  apply misses (b:=box85153a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85153a1
private def shape85153o1 : Shape 85153:=doubleShape curve85153a0 curve85153a1 17 5009 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no85153a0 no85153a1
theorem viaConic85153 : PowerfulEuclid.Cube.Primitive.SquareGoal 85153:=squareGoal (by decide +kernel) (clearNorm 85153 17 (by norm_num) (by decide) (by decide) [shape85153o0,shape85153o1] (by decide +kernel))
private def curve85201a0 : Chart := ⟨85201,13551876,20852785,402080143716049,14944141532736,1391864267752104510,3710922927664,137924138545,-50773,-652227368994785233284,309456,3975255996290356275011,265824,64,3⟩
private def box85201a0 := curve85201a0.asBox
private theorem pass85201a0 : window curve85201a0 box85201a0 qs29 0 4=true := by decide +kernel
private theorem no85201a0 {u v:ℤ} : ¬ Parameters curve85201a0 u v := by
  apply misses (b:=box85201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85201a0
private def shape85201o0 : Shape 85201:=primeShape curve85201a0 (by
  constructor
  · change Nat.Prime 85201;norm_num
  · decide +kernel) no85201a0
theorem viaConic85201 : PowerfulEuclid.Cube.Primitive.SquareGoal 85201:=squareGoal (by decide +kernel) (clearNorm 85201 85201 (by norm_num) (by decide) (by decide) [shape85201o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,103,5,3,0,7,3,5,0,3,0,13,3,0,0,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,163]
private def accepted : List ℕ:=[84817,84881,84913,84961,84977,85009,85073,85121,85153,85201]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5297+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5297 {b : ℕ} (lo : 84753≤b) (hi : b<85265) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5297,by omega⟩
  have eq : 16*(5297+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic84817
  · exact viaConic84881
  · exact viaConic84913
  · exact viaConic84961
  · exact viaConic84977
  · exact viaConic85009
  · exact viaConic85073
  · exact viaConic85121
  · exact viaConic85153
  · exact viaConic85201
#print axioms conicRange5297
end PrimeQuartic191889.AllSmall
