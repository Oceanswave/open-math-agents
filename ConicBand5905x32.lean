import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve94513a0 : Chart := ⟨94513,25360191,14181596,305402972863196,34862323748625,1425679810169405241,-31617663054097,-3609215703544,-46663,6887334285008533094863,-14619,2157725390835131588492,245928,57,2⟩
private def box94513a0 := curve94513a0.asBox
private theorem pass94513a0 : window curve94513a0 box94513a0 qs29 0 3=true := by decide +kernel
private theorem no94513a0 {u v:ℤ} : ¬ Parameters curve94513a0 u v := by
  apply misses (b:=box94513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94513a0
private def shape94513o0 : Shape 94513:=primeShape curve94513a0 (by
  constructor
  · change Nat.Prime 94513;norm_num
  · decide +kernel) no94513a0
theorem viaConic94513 : PowerfulEuclid.Cube.Primitive.SquareGoal 94513:=squareGoal (by decide +kernel) (clearNorm 94513 94513 (by norm_num) (by decide) (by decide) [shape94513o0] (by decide +kernel))
private def curve94529a0 : Chart := ⟨94529,27822017,8403640,77103509617182307,3180772286410192,401244421148172845315,-23000656728736851,-948852417422213,3565874,-426816391753924346143861265,1615059,-193314080881629945578211241,245897,11,10⟩
private def box94529a0 := curve94529a0.asBox
private theorem pass94529a0 : window curve94529a0 box94529a0 qs29 0 11=true := by decide +kernel
private theorem no94529a0 {u v:ℤ} : ¬ Parameters curve94529a0 u v := by
  apply misses (b:=box94529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94529a0
private def shape94529o0 : Shape 94529:=primeShape curve94529a0 (by
  constructor
  · change Nat.Prime 94529;norm_num
  · decide +kernel) no94529a0
theorem viaConic94529 : PowerfulEuclid.Cube.Primitive.SquareGoal 94529:=squareGoal (by decide +kernel) (clearNorm 94529 94529 (by norm_num) (by decide) (by decide) [shape94529o0] (by decide +kernel))
private def curve94561a0 : Chart := ⟨94561,29068884,737495,50719576915,5913162,273456665683248,-21471308318,-2503241,778,-90063951434025373,-5281,611346693474406163,245835,21,4⟩
private def box94561a0 := curve94561a0.asBox
private theorem pass94561a0 : window curve94561a0 box94561a0 qs29 0 5=true := by decide +kernel
private theorem no94561a0 {u v:ℤ} : ¬ Parameters curve94561a0 u v := by
  apply misses (b:=box94561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94561a0
private def shape94561o0 : Shape 94561:=primeShape curve94561a0 (by
  constructor
  · change Nat.Prime 94561;norm_num
  · decide +kernel) no94561a0
theorem viaConic94561 : PowerfulEuclid.Cube.Primitive.SquareGoal 94561:=squareGoal (by decide +kernel) (clearNorm 94561 94561 (by norm_num) (by decide) (by decide) [shape94561o0] (by decide +kernel))
private def shape94673o0 : Shape 94673:=badShape 94673 17 16654804 23899151 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve94673a0 : Chart := ⟨94673,22099516,18977969,4343623939094981587918153440349699809407,159731099646048726624764919044761863514,19749809245735495041268127686405290124041032,-1363370712960532103610752979771912344541,-50136178053152873498918561412569938639,554615488744032439,-3438085255262790724277888646266974218426572372186644139849924,353986520352548561,-2194377656026062553473893416225920036999739451814581018016035,245617,18,8⟩
private def box94673a0 := curve94673a0.asBox
private theorem pass94673a0 : window curve94673a0 box94673a0 qs29 0 9=true := by decide +kernel
private theorem no94673a0 {u v:ℤ} : ¬ Parameters curve94673a0 u v := by
  apply misses (b:=box94673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94673a0
private def curve94673a1 : Chart := ⟨94673,22099516,18977969,5618102606161114063060392757172845203316614550500328640,206598388692180167738513905252008053876308230811122681,25544673376833778761007208716299727977173902073243837672002,1696540256766533047880391714535602951991079658666105719,62388053043923304029503204316491491140909593035918101,-5334637895316403356522809,-41150944006219525508102669226814438791367391910796146371089827952765437671038380102,-75465286597870221540166779,-582132816536384144540805932647077475163505912107247750334834268358752703926261109673,245617,36,4⟩
private def box94673a1 := curve94673a1.asBox
private theorem pass94673a1 : window curve94673a1 box94673a1 qs29 0 5=true := by decide +kernel
private theorem no94673a1 {u v:ℤ} : ¬ Parameters curve94673a1 u v := by
  apply misses (b:=box94673a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94673a1
private def shape94673o1 : Shape 94673:=doubleShape curve94673a0 curve94673a1 17 5569 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94673a0 no94673a1
theorem viaConic94673 : PowerfulEuclid.Cube.Primitive.SquareGoal 94673:=squareGoal (by decide +kernel) (clearNorm 94673 17 (by norm_num) (by decide) (by decide) [shape94673o0,shape94673o1] (by decide +kernel))
private def shape94769o0 : Shape 94769:=badShape 94769 97 2006953 29105120 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve94769a0 : Chart := ⟨94769,18818935,22293128,138695097027482981471001482939431868573960864,36103177612011389260258718700395684149365651,337963959008011283756645777093566818566016988679,-23695611167933989136661996799257270082286747,-6168111757054853519767628650169134042038064,-73037836253417041742,4217208698589759303857596033718641446191641149952054493899371808281,-102318615272210612679,5907882496086925188674929177514729268750700703846501208481162576369,245430,17,16⟩
private def box94769a0 := curve94769a0.asBox
private theorem pass94769a0 : window curve94769a0 box94769a0 qs29 0 17=true := by decide +kernel
private theorem no94769a0 {u v:ℤ} : ¬ Parameters curve94769a0 u v := by
  apply misses (b:=box94769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94769a0
private def curve94769a1 : Chart := ⟨94769,18818935,22293128,602907535201229287477305571312350994847440751973115552127649441901,156940499653544197544074807683686907508925155195147725327263361531,1469129204127479186088185242108071065150452666872608260599856045475992,-221017390452578094149563482868389744085707889655161046550235402329,-57532171460044726674364933347826790435775136250860543877730239498,-5555397439032716552313225617681,2991926093415069154027096577922801446971443414321830147612796260336138969309448386370027981733453599,3890302698234934945017892237228,-2095169298302944485349406389228269515012502872085212108083417171287203135858941736527300069862272133,245430,19,14⟩
private def box94769a1 := curve94769a1.asBox
private theorem pass94769a1 : window curve94769a1 box94769a1 qs29 0 15=true := by decide +kernel
private theorem no94769a1 {u v:ℤ} : ¬ Parameters curve94769a1 u v := by
  apply misses (b:=box94769a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94769a1
private def shape94769o1 : Shape 94769:=doubleShape curve94769a0 curve94769a1 97 977 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no94769a0 no94769a1
theorem viaConic94769 : PowerfulEuclid.Cube.Primitive.SquareGoal 94769:=squareGoal (by decide +kernel) (clearNorm 94769 97 (by norm_num) (by decide) (by decide) [shape94769o0,shape94769o1] (by decide +kernel))
private def curve94849a0 : Chart := ⟨94849,26161343,12995280,63473105844621,3270775381861,315791168469569780,31200714023474,1607775859815,-10365,-1608955638048482430617,-188528,-29265141199228586172635,245275,22,6⟩
private def box94849a0 := curve94849a0.asBox
private theorem pass94849a0 : window curve94849a0 box94849a0 qs29 0 7=true := by decide +kernel
private theorem no94849a0 {u v:ℤ} : ¬ Parameters curve94849a0 u v := by
  apply misses (b:=box94849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94849a0
private def shape94849o0 : Shape 94849:=primeShape curve94849a0 (by
  constructor
  · change Nat.Prime 94849;norm_num
  · decide +kernel) no94849a0
theorem viaConic94849 : PowerfulEuclid.Cube.Primitive.SquareGoal 94849:=squareGoal (by decide +kernel) (clearNorm 94849 94849 (by norm_num) (by decide) (by decide) [shape94849o0] (by decide +kernel))
private def curve94961a0 : Chart := ⟨94961,12194116,26601185,37318382855,5969121984,68531338947298,-14032702049,-2244548233,211,-5437385948550999,-1558,40149039373660931,245058,19,18⟩
private def box94961a0 := curve94961a0.asBox
private theorem pass94961a0 : window curve94961a0 box94961a0 qs29 0 19=true := by decide +kernel
private theorem no94961a0 {u v:ℤ} : ¬ Parameters curve94961a0 u v := by
  apply misses (b:=box94961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass94961a0
private def shape94961o0 : Shape 94961:=primeShape curve94961a0 (by
  constructor
  · change Nat.Prime 94961;norm_num
  · decide +kernel) no94961a0
theorem viaConic94961 : PowerfulEuclid.Cube.Primitive.SquareGoal 94961:=squareGoal (by decide +kernel) (clearNorm 94961 94961 (by norm_num) (by decide) (by decide) [shape94961o0] (by decide +kernel))
private def ws : Array ℕ:=#[107,3,0,0,3,0,7,3,37,5,3,103,0,3,5,11,3,19,0,3,7,53,3,0,5,3,11,7,3,5,0,3]
private def accepted : List ℕ:=[94513,94529,94561,94673,94769,94849,94961]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5905+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5905 {b : ℕ} (lo : 94481≤b) (hi : b<94993) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5905,by omega⟩
  have eq : 16*(5905+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic94513
  · exact viaConic94529
  · exact viaConic94561
  · exact viaConic94673
  · exact viaConic94769
  · exact viaConic94849
  · exact viaConic94961
#print axioms conicRange5905
end PrimeQuartic191889.AllSmall
