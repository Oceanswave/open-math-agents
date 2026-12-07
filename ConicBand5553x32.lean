import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve88897a0 : Chart := ⟨88897,26093548,4653063,3032817578525471012437843,55231288744166340740558,15439221574201459174006565244,-1430644036347322256676817,-26053764137055546701695,-11422653884,83191262986329756133358264815718933769,25413908059,-185089658700777823220355425148628758083,257491,16,7⟩
private def box88897a0 := curve88897a0.asBox
private theorem pass88897a0 : window curve88897a0 box88897a0 qs29 0 8=true := by decide +kernel
private theorem no88897a0 {u v:ℤ} : ¬ Parameters curve88897a0 u v := by
  apply misses (b:=box88897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88897a0
private def shape88897o0 : Shape 88897:=primeShape curve88897a0 (by
  constructor
  · change Nat.Prime 88897;norm_num
  · decide +kernel) no88897a0
theorem viaConic88897 : PowerfulEuclid.Cube.Primitive.SquareGoal 88897:=squareGoal (by decide +kernel) (clearNorm 88897 88897 (by norm_num) (by decide) (by decide) [shape88897o0] (by decide +kernel))
private def shape88961o0 : Shape 88961:=badShape 88961 17 11402116 23959015 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve88961a0 : Chart := ⟨88961,13758041,22688300,30641258004595714896972452788950921285596160057,3108841903216038062419968315919017773349957932,91987770160688467307237858623095546303218902547365,14347527836045085775576189451909305033276335574,1455690746690803260120859761711946130931936017,-1419288825343502457743,-61132387758773505604598762186862159943084648797877453858613192669737715,-1054095215171723819776,-45402568017083992726311594640922093156581652972392481272406324500517487,257352,16,14⟩
private def box88961a0 := curve88961a0.asBox
private theorem pass88961a0 : window curve88961a0 box88961a0 qs29 0 15=true := by decide +kernel
private theorem no88961a0 {u v:ℤ} : ¬ Parameters curve88961a0 u v := by
  apply misses (b:=box88961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88961a0
private def curve88961a1 : Chart := ⟨88961,13758041,22688300,11384363713786461689203330754559850521257877926158194017411031117,1155050061618164409115538683977365670465487028030330419135822880,34176868085554395617920365940237578778331327528424844068842243623457,5629315379587469873249438514104892755295192587356025210251714006,571146639331849208683868518923147510715728593251455390690420293,524370251724411178679672454253,8861701678917846573678642147321781001137252507741780963668956522383998181295958831685377913269459,-881003299124440243839031745873,-14888694370645517914972831738006661859355349803089328949321916208457460116631844505844427276913236,257352,27,8⟩
private def box88961a1 := curve88961a1.asBox
private theorem pass88961a1 : window curve88961a1 box88961a1 qs29 0 9=true := by decide +kernel
private theorem no88961a1 {u v:ℤ} : ¬ Parameters curve88961a1 u v := by
  apply misses (b:=box88961a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88961a1
private def shape88961o1 : Shape 88961:=doubleShape curve88961a0 curve88961a1 17 5233 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no88961a0 no88961a1
theorem viaConic88961 : PowerfulEuclid.Cube.Primitive.SquareGoal 88961:=squareGoal (by decide +kernel) (clearNorm 88961 17 (by norm_num) (by decide) (by decide) [shape88961o0,shape88961o1] (by decide +kernel))
private def curve88993a0 : Chart := ⟨88993,25499529,7387604,1084735063231,6041750000,5468661788469187,264293953657,1472062671,-1838,-2449007534545484919,-15213,-20270267477171089267,257283,13,10⟩
private def box88993a0 := curve88993a0.asBox
private theorem pass88993a0 : window curve88993a0 box88993a0 qs29 0 11=true := by decide +kernel
private theorem no88993a0 {u v:ℤ} : ¬ Parameters curve88993a0 u v := by
  apply misses (b:=box88993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass88993a0
private def shape88993o0 : Shape 88993:=primeShape curve88993a0 (by
  constructor
  · change Nat.Prime 88993;norm_num
  · decide +kernel) no88993a0
theorem viaConic88993 : PowerfulEuclid.Cube.Primitive.SquareGoal 88993:=squareGoal (by decide +kernel) (clearNorm 88993 88993 (by norm_num) (by decide) (by decide) [shape88993o0] (by decide +kernel))
private def curve89009a0 : Chart := ⟨89009,23132873,13040440,9126459760200557490053,1660272105346882647557,38312341485250089482309180,4556237904418725612652,828864082765025125305,-307907088,-5889283091668038673124426223407753,-1894011353,-36226412029365835690475300941254066,257248,21,8⟩
private def box89009a0 := curve89009a0.asBox
private theorem pass89009a0 : window curve89009a0 box89009a0 qs29 0 9=true := by decide +kernel
private theorem no89009a0 {u v:ℤ} : ¬ Parameters curve89009a0 u v := by
  apply misses (b:=box89009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89009a0
private def shape89009o0 : Shape 89009:=primeShape curve89009a0 (by
  constructor
  · change Nat.Prime 89009;norm_num
  · decide +kernel) no89009a0
theorem viaConic89009 : PowerfulEuclid.Cube.Primitive.SquareGoal 89009:=squareGoal (by decide +kernel) (clearNorm 89009 89009 (by norm_num) (by decide) (by decide) [shape89009o0] (by decide +kernel))
private def curve89041a0 : Chart := ⟨89041,22237964,14540175,258834825,22237964,1145190020534,-106842959,-9179483,-14,6618030884197,333,-157414591745543,257179,20,7⟩
private def box89041a0 := curve89041a0.asBox
private theorem pass89041a0 : window curve89041a0 box89041a0 qs29 0 8=true := by decide +kernel
private theorem no89041a0 {u v:ℤ} : ¬ Parameters curve89041a0 u v := by
  apply misses (b:=box89041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89041a0
private def shape89041o0 : Shape 89041:=primeShape curve89041a0 (by
  constructor
  · change Nat.Prime 89041;norm_num
  · decide +kernel) no89041a0
theorem viaConic89041 : PowerfulEuclid.Cube.Primitive.SquareGoal 89041:=squareGoal (by decide +kernel) (clearNorm 89041 89041 (by norm_num) (by decide) (by decide) [shape89041o0] (by decide +kernel))
private def curve89057a0 : Chart := ⟨89057,25214992,8398127,12519272185823,8978292959488,5612407025854532,-5481805146602,-3931318995425,-4157,10215830927564263461,-21716,53367087905457191561,257144,134,14⟩
private def box89057a0 := curve89057a0.asBox
private theorem pass89057a0 : window curve89057a0 box89057a0 qs29 0 15=true := by decide +kernel
private theorem no89057a0 {u v:ℤ} : ¬ Parameters curve89057a0 u v := by
  apply misses (b:=box89057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89057a0
private def shape89057o0 : Shape 89057:=primeShape curve89057a0 (by
  constructor
  · change Nat.Prime 89057;norm_num
  · decide +kernel) no89057a0
theorem viaConic89057 : PowerfulEuclid.Cube.Primitive.SquareGoal 89057:=squareGoal (by decide +kernel) (clearNorm 89057 89057 (by norm_num) (by decide) (by decide) [shape89057o0] (by decide +kernel))
private def curve89137a0 : Chart := ⟨89137,24583688,10191753,1279993,1058,6344276346,-260112,-215,2,-2578486615,37,-47702002378,256971,28,4⟩
private def box89137a0 := curve89137a0.asBox
private theorem pass89137a0 : window curve89137a0 box89137a0 qs29 0 5=true := by decide +kernel
private theorem no89137a0 {u v:ℤ} : ¬ Parameters curve89137a0 u v := by
  apply misses (b:=box89137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89137a0
private def shape89137o0 : Shape 89137:=primeShape curve89137a0 (by
  constructor
  · change Nat.Prime 89137;norm_num
  · decide +kernel) no89137a0
theorem viaConic89137 : PowerfulEuclid.Cube.Primitive.SquareGoal 89137:=squareGoal (by decide +kernel) (clearNorm 89137 89137 (by norm_num) (by decide) (by decide) [shape89137o0] (by decide +kernel))
private def curve89153a0 : Chart := ⟨89153,26606536,838591,1221481465076114,1170561218867,6300394328073313006,-480054938734841,-460042751589,61458,-152177419581992092660553,-494833,1225266182824301037903925,256936,11,9⟩
private def box89153a0 := curve89153a0.asBox
private theorem pass89153a0 : window curve89153a0 box89153a0 qs29 0 10=true := by decide +kernel
private theorem no89153a0 {u v:ℤ} : ¬ Parameters curve89153a0 u v := by
  apply misses (b:=box89153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89153a0
private def shape89153o0 : Shape 89153:=primeShape curve89153a0 (by
  constructor
  · change Nat.Prime 89153;norm_num
  · decide +kernel) no89153a0
theorem viaConic89153 : PowerfulEuclid.Cube.Primitive.SquareGoal 89153:=squareGoal (by decide +kernel) (clearNorm 89153 89153 (by norm_num) (by decide) (by decide) [shape89153o0] (by decide +kernel))
private def curve89329a0 : Chart := ⟨89329,23633335,12421008,773889830730377,51834478556295,3618579590776803520,49839253024054,3338190514403,-347975,-81092101940263370216428,21517,5014322170985406816429,256557,12,12⟩
private def box89329a0 := curve89329a0.asBox
private theorem pass89329a0 : window curve89329a0 box89329a0 qs29 0 13=true := by decide +kernel
private theorem no89329a0 {u v:ℤ} : ¬ Parameters curve89329a0 u v := by
  apply misses (b:=box89329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass89329a0
private def shape89329o0 : Shape 89329:=primeShape curve89329a0 (by
  constructor
  · change Nat.Prime 89329;norm_num
  · decide +kernel) no89329a0
theorem viaConic89329 : PowerfulEuclid.Cube.Primitive.SquareGoal 89329:=squareGoal (by decide +kernel) (clearNorm 89329 89329 (by norm_num) (by decide) (by decide) [shape89329o0] (by decide +kernel))
private def ws : Array ℕ:=#[23,5,3,0,11,3,5,0,3,0,0,3,0,0,3,7,5,3,0,0,3,5,7,3,29,31,3,19,13,3,0,5]
private def accepted : List ℕ:=[88897,88961,88993,89009,89041,89057,89137,89153,89329]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5553+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5553 {b : ℕ} (lo : 88849≤b) (hi : b<89361) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5553,by omega⟩
  have eq : 16*(5553+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic88897
  · exact viaConic88961
  · exact viaConic88993
  · exact viaConic89009
  · exact viaConic89041
  · exact viaConic89057
  · exact viaConic89137
  · exact viaConic89153
  · exact viaConic89329
#print axioms conicRange5553
end PrimeQuartic191889.AllSmall
