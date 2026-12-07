import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve24929a0 : Chart := ⟨24929,3903383,505820,289182866132028384695798865229427601084,151950371649107436010265225589885642437,438006111890811184150193665374019345099351,-96113264110671211371327787495141335881,-50502460250731285754253744939713560869,-172123267962842807,25057083635585580522207169179467652899725481390763556911862,-167437089793127197,24374886744255537217719302385392949048398379168305237483545,668189,66,21⟩
private def box24929a0 := curve24929a0.asBox
private theorem pass24929a0 : window curve24929a0 box24929a0 qs29 0 22=true := by decide +kernel
private theorem no24929a0 {u v:ℤ} : ¬ Parameters curve24929a0 u v := by
  apply misses (b:=box24929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤21 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24929a0
private def curve24929a1 : Chart := ⟨24929,3903383,505820,2022271003633796485134334830620863279882766017157177310228656,1062596946656841949063034764679816016921646693776457016600737,3062999794347314025587526712990615704054024697835278554823400141,498691579205526652061351977833029163747048006557847337503,262036170441590252018629540829352309078226343087548614152,4924064034314719411365820058,3719318238555512508759643208560076086654977621830982195687912929082212684297333488322541,61617788327874050373816082833,46542076291095453420016633014029531435252648646810367441881530279107420594665481247937563,668189,89,15⟩
private def box24929a1 := curve24929a1.asBox
private theorem pass24929a1 : window curve24929a1 box24929a1 qs29 0 16=true := by decide +kernel
private theorem no24929a1 {u v:ℤ} : ¬ Parameters curve24929a1 u v := by
  apply misses (b:=box24929a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24929a1
private def shape24929o0 : Shape 24929:=doubleShape curve24929a0 curve24929a1 97 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no24929a0 no24929a1
private def shape24929o1 : Shape 24929:=badShape 24929 97 1898692 3447785 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic24929 : PowerfulEuclid.Cube.Primitive.SquareGoal 24929:=squareGoal (by decide +kernel) (clearNorm 24929 97 (by norm_num) (by decide) (by decide) [shape24929o0,shape24929o1] (by decide +kernel))
private def curve24977a0 : Chart := ⟨24977,3293368,2176153,152828074635343916,66130211746548131,136131933986345371672,32501003876368865,14063504192197651,-2771221,-80227786392569450940491702,6395924,185164165707140777634520469,667226,87,25⟩
private def box24977a0 := curve24977a0.asBox
private theorem pass24977a0 : window curve24977a0 box24977a0 qs29 0 26=true := by decide +kernel
private theorem no24977a0 {u v:ℤ} : ¬ Parameters curve24977a0 u v := by
  apply misses (b:=box24977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass24977a0
private def shape24977o0 : Shape 24977:=primeShape curve24977a0 (by
  constructor
  · change Nat.Prime 24977;norm_num
  · decide +kernel) no24977a0
theorem viaConic24977 : PowerfulEuclid.Cube.Primitive.SquareGoal 24977:=squareGoal (by decide +kernel) (clearNorm 24977 24977 (by norm_num) (by decide) (by decide) [shape24977o0] (by decide +kernel))
private def shape25009o0 : Shape 25009:=badShape 25009 89 2091240 3356873 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve25009a0 : Chart := ⟨25009,2745080,2847177,12169928804750995204302668277566692,4441307310261061827994982330397265,6681067667305937892742577820682048560,-2507745373146405335283875207713661,-915179376701075808865481551601467,-401473029344530,552710411643458928994678499250492543762864084158497,-1354865152349463,1865251265568363676295729550458170620334151640697187,666585,73,47⟩
private def box25009a0 := curve25009a0.asBox
private theorem pass25009a0 : window curve25009a0 box25009a0 qs29 0 48=true := by decide +kernel
private theorem no25009a0 {u v:ℤ} : ¬ Parameters curve25009a0 u v := by
  apply misses (b:=box25009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤47 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25009a0
private def curve25009a1 : Chart := ⟨25009,2745080,2847177,1676757237427923752145441437950328575122380391015539218,611917645172627626414807369972352928422782278295838513,920508964730158519173342049631931226387332413687119698858,-806066477797773856231446537313856070399364621702184619,-294166794057336129972450176001753716583379638230809397,-2491454287843805230545488,1102507662468800938927334986194836216222595750819440529135890322580936935545032921,16489228459110188919543625,-7296742634640429655544660813199192140260323164333948745223306975527985991858694198,666585,70,50⟩
private def box25009a1 := curve25009a1.asBox
private theorem pass25009a1 : window curve25009a1 box25009a1 qs29 0 51=true := by decide +kernel
private theorem no25009a1 {u v:ℤ} : ¬ Parameters curve25009a1 u v := by
  apply misses (b:=box25009a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25009a1
private def shape25009o1 : Shape 25009:=doubleShape curve25009a0 curve25009a1 89 281 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no25009a0 no25009a1
theorem viaConic25009 : PowerfulEuclid.Cube.Primitive.SquareGoal 25009:=squareGoal (by decide +kernel) (clearNorm 25009 89 (by norm_num) (by decide) (by decide) [shape25009o0,shape25009o1] (by decide +kernel))
private def curve25057a0 : Chart := ⟨25057,3963087,161432,60209512,3963087,119279671497,13445721,885019,-3,-79911020567,-659,-17553787517884,665627,103,7⟩
private def box25057a0 := curve25057a0.asBox
private theorem pass25057a0 : window curve25057a0 box25057a0 qs29 0 8=true := by decide +kernel
private theorem no25057a0 {u v:ℤ} : ¬ Parameters curve25057a0 u v := by
  apply misses (b:=box25057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25057a0
private def shape25057o0 : Shape 25057:=primeShape curve25057a0 (by
  constructor
  · change Nat.Prime 25057;norm_num
  · decide +kernel) no25057a0
theorem viaConic25057 : PowerfulEuclid.Cube.Primitive.SquareGoal 25057:=squareGoal (by decide +kernel) (clearNorm 25057 25057 (by norm_num) (by decide) (by decide) [shape25057o0] (by decide +kernel))
private def curve25073a0 : Chart := ⟨25073,3857164,940511,561485666133718313,3181537461062236,1101196612502507173474,-75917677446426084,-430171150077271,-9061558,1349186480428797712462992005,-9916465,1476474631806733180731097678,665309,44,19⟩
private def box25073a0 := curve25073a0.asBox
private theorem pass25073a0 : window curve25073a0 box25073a0 qs29 0 20=true := by decide +kernel
private theorem no25073a0 {u v:ℤ} : ¬ Parameters curve25073a0 u v := by
  apply misses (b:=box25073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25073a0
private def shape25073o0 : Shape 25073:=primeShape curve25073a0 (by
  constructor
  · change Nat.Prime 25073;norm_num
  · decide +kernel) no25073a0
theorem viaConic25073 : PowerfulEuclid.Cube.Primitive.SquareGoal 25073:=squareGoal (by decide +kernel) (clearNorm 25073 25073 (by norm_num) (by decide) (by decide) [shape25073o0] (by decide +kernel))
private def curve25121a0 : Chart := ⟨25121,3774656,1266865,1305,64,2490232,-469,-23,0,1,1,-894958,664355,39,23⟩
private def box25121a0 := curve25121a0.asBox
private theorem pass25121a0 : window curve25121a0 box25121a0 qs29 0 24=true := by decide +kernel
private theorem no25121a0 {u v:ℤ} : ¬ Parameters curve25121a0 u v := by
  apply misses (b:=box25121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25121a0
private def shape25121o0 : Shape 25121:=primeShape curve25121a0 (by
  constructor
  · change Nat.Prime 25121;norm_num
  · decide +kernel) no25121a0
theorem viaConic25121 : PowerfulEuclid.Cube.Primitive.SquareGoal 25121:=squareGoal (by decide +kernel) (clearNorm 25121 25121 (by norm_num) (by decide) (by decide) [shape25121o0] (by decide +kernel))
private def curve25153a0 : Chart := ⟨25153,3560391,1799236,46356780809729,64274427,87470540928336096,12801502180867,17749490,-86301,-2084612346277658196637,-157705,-3809385639444711948884,663721,35,27⟩
private def box25153a0 := curve25153a0.asBox
private theorem pass25153a0 : window curve25153a0 box25153a0 qs29 0 28=true := by decide +kernel
private theorem no25153a0 {u v:ℤ} : ¬ Parameters curve25153a0 u v := by
  apply misses (b:=box25153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25153a0
private def shape25153o0 : Shape 25153:=primeShape curve25153a0 (by
  constructor
  · change Nat.Prime 25153;norm_num
  · decide +kernel) no25153a0
theorem viaConic25153 : PowerfulEuclid.Cube.Primitive.SquareGoal 25153:=squareGoal (by decide +kernel) (clearNorm 25153 25153 (by norm_num) (by decide) (by decide) [shape25153o0] (by decide +kernel))
private def curve25169a0 : Chart := ⟨25169,3992560,59047,340976168551,7025590,681317618485790,41302020245,851001,-7292,-601788034761592399,-13359,-1102480301204074720,663405,41,16⟩
private def box25169a0 := curve25169a0.asBox
private theorem pass25169a0 : window curve25169a0 box25169a0 qs29 0 17=true := by decide +kernel
private theorem no25169a0 {u v:ℤ} : ¬ Parameters curve25169a0 u v := by
  apply misses (b:=box25169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25169a0
private def shape25169o0 : Shape 25169:=primeShape curve25169a0 (by
  constructor
  · change Nat.Prime 25169;norm_num
  · decide +kernel) no25169a0
theorem viaConic25169 : PowerfulEuclid.Cube.Primitive.SquareGoal 25169:=squareGoal (by decide +kernel) (clearNorm 25169 25169 (by norm_num) (by decide) (by decide) [shape25169o0] (by decide +kernel))
private def curve25297a0 : Chart := ⟨25297,303308,4012047,78255699375632051155855446048477927,1968693328094825866788017610184036,24901106335704509936329545897858123986,-27430731959866946516611097484492775,-690080076275740247320054994845837,-1115521145233608,9736836314485181881090818584660818772519966898565465,1547878233604103,-13510669035503945817925224930296664076120266480122462,660886,142,30⟩
private def box25297a0 := curve25297a0.asBox
private theorem pass25297a0 : window curve25297a0 box25297a0 qs29 0 31=true := by decide +kernel
private theorem no25297a0 {u v:ℤ} : ¬ Parameters curve25297a0 u v := by
  apply misses (b:=box25297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25297a0
private def curve25297a1 : Chart := ⟨25297,303308,4012047,3672300316966921152066360958521576069174132809275676631,92384748848375851773702820083230683893413618995261268,1168532661761996215736009230516063556007347049745855514762,225592680848393653382665694954555789529467678221262218,5675277445561484093848122657913170565025534185502175,11578705250028315441571303,831165808796325638646334975013203951580280676877085308512422156757680316593258497,-6962632496638537236478971,-499805629857103205777892379390352376639702649739345577499246520766847098380988662,660886,79,58⟩
private def box25297a1 := curve25297a1.asBox
private theorem pass25297a1 : window curve25297a1 box25297a1 qs29 0 59=true := by decide +kernel
private theorem no25297a1 {u v:ℤ} : ¬ Parameters curve25297a1 u v := by
  apply misses (b:=box25297a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤58 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25297a1
private def shape25297o0 : Shape 25297:=doubleShape curve25297a0 curve25297a1 41 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no25297a0 no25297a1
private def curve25297a2 : Chart := ⟨25297,2233457,3346668,1004669771402690908286821529648512913721089527,8148565094357486497882491026752203525275032,1483044535296964618639306153770119298557612208609,311959701819890839525325107216260686356140502,2530208442070106054219365951301078188983095,-351493501343394711697,-161862652860604164412926657134460065613995962097377887201106788771285,-658148036777634467431,-303076975251816561744671257188894875779448541523595348474095193353588,660886,49,25⟩
private def box25297a2 := curve25297a2.asBox
private theorem pass25297a2 : window curve25297a2 box25297a2 qs29 0 26=true := by decide +kernel
private theorem no25297a2 {u v:ℤ} : ¬ Parameters curve25297a2 u v := by
  apply misses (b:=box25297a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25297a2
private def curve25297a3 : Chart := ⟨25297,2233457,3346668,5322947315268398566387311445905170482520244104963114289693199,43172775696982186480997763608788673954740088669813693756672,7857475314068006447313987133296728879036806285629173559733119369,-1967033956233299829811143589233850075069297734593462633256608,-15954002688926801318149079695422090750330120474206628721425,-6385602001735181472456724804,18541487009678369129392971799915756755600314836006328055218053885596271879381201363757696913,51637355366977453569953248459,-149936271238137207872645214511345997066372982486532844390365565750619718332888572313540876367,660886,44,28⟩
private def box25297a3 := curve25297a3.asBox
private theorem pass25297a3 : window curve25297a3 box25297a3 qs29 0 29=true := by decide +kernel
private theorem no25297a3 {u v:ℤ} : ¬ Parameters curve25297a3 u v := by
  apply misses (b:=box25297a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25297a3
private def shape25297o1 : Shape 25297:=doubleShape curve25297a2 curve25297a3 41 617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no25297a2 no25297a3
theorem viaConic25297 : PowerfulEuclid.Cube.Primitive.SquareGoal 25297:=squareGoal (by decide +kernel) (clearNorm 25297 41 (by norm_num) (by decide) (by decide) [shape25297o0,shape25297o1] (by decide +kernel))
private def curve25313a0 : Chart := ⟨25313,3153841,2504504,229765230037140760102409999616816646900633,89388610564569841012912142177302186943160,196011664345694391911577541747493542462749647,25696118135825825029398614169298942952737,9996901170352113433080349112439433333537,5775425244400485213,126604486195688997346425684462329133252823172982275089542165068,-1828257367198081687,-40077669576281287108294508545890497985449330119794042756955609,660572,58,39⟩
private def box25313a0 := curve25313a0.asBox
private theorem pass25313a0 : window curve25313a0 box25313a0 qs29 0 40=true := by decide +kernel
private theorem no25313a0 {u v:ℤ} : ¬ Parameters curve25313a0 u v := by
  apply misses (b:=box25313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25313a0
private def curve25313a1 : Chart := ⟨25313,3153841,2504504,675110775714508323102604076990459798039812825146016907041,262647286528579309702410706978816106577613432887390984360,575933907796650419804511953132785252687184576416524368892679,-281751301162430816155780065565128434140563301356511055355,-109613440324499770969451054309872276272956491403348865239,-36376279698132139271917121,8743429629139773358909455373884130260106133011175049342900478779387980913081237359749,418136124726950718248449416,-100503509767631110839524490342932155622290780547325487100988217965006009583476320065385,660572,55,41⟩
private def box25313a1 := curve25313a1.asBox
private theorem pass25313a1 : window curve25313a1 box25313a1 qs29 0 42=true := by decide +kernel
private theorem no25313a1 {u v:ℤ} : ¬ Parameters curve25313a1 u v := by
  apply misses (b:=box25313a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25313a1
private def shape25313o0 : Shape 25313:=doubleShape curve25313a0 curve25313a1 17 1489 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no25313a0 no25313a1
private def shape25313o1 : Shape 25313:=badShape 25313 17 2809519 2885456 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic25313 : PowerfulEuclid.Cube.Primitive.SquareGoal 25313:=squareGoal (by decide +kernel) (clearNorm 25313 17 (by norm_num) (by decide) (by decide) [shape25313o0,shape25313o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,139,3,7,0,3,109,0,3,0,5,3,0,0,3,5,0,3,0,0,3,11,151,3,7,5,3,0,0,3,5]
private def accepted : List ℕ:=[24929,24977,25009,25057,25073,25121,25153,25169,25297,25313]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1553+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1553 {b : ℕ} (lo : 24849≤b) (hi : b<25361) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1553,by omega⟩
  have eq : 16*(1553+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic24929
  · exact viaConic24977
  · exact viaConic25009
  · exact viaConic25057
  · exact viaConic25073
  · exact viaConic25121
  · exact viaConic25153
  · exact viaConic25169
  · exact viaConic25297
  · exact viaConic25313
#print axioms conicRange1553
end PrimeQuartic191889.AllSmall
