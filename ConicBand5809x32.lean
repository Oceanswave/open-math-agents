import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve92993a0 : Chart := ⟨92993,17854049,22031984,7399207868229,2066412106000,15083459848019147,-113914599814,-31813474131,-12412,2882284850086799113,-26243,6094086474446331705,248937,25,13⟩
private def box92993a0 := curve92993a0.asBox
private theorem pass92993a0 : window curve92993a0 box92993a0 qs29 0 14=true := by decide +kernel
private theorem no92993a0 {u v:ℤ} : ¬ Parameters curve92993a0 u v := by
  apply misses (b:=box92993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass92993a0
private def shape92993o0 : Shape 92993:=primeShape curve92993a0 (by
  constructor
  · change Nat.Prime 92993;norm_num
  · decide +kernel) no92993a0
theorem viaConic92993 : PowerfulEuclid.Cube.Primitive.SquareGoal 92993:=squareGoal (by decide +kernel) (clearNorm 92993 92993 (by norm_num) (by decide) (by decide) [shape92993o0] (by decide +kernel))
private def curve93089a0 : Chart := ⟨93089,28314065,2232088,68122610524802933,524092338634397,362256318950794310432,7788681193137099,59921193711488,-1517177,-62838363397068149111292510,-4480366,-185567581672981224314081467,248745,13,7⟩
private def box93089a0 := curve93089a0.asBox
private theorem pass93089a0 : window curve93089a0 box93089a0 qs29 0 8=true := by decide +kernel
private theorem no93089a0 {u v:ℤ} : ¬ Parameters curve93089a0 u v := by
  apply misses (b:=box93089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93089a0
private def shape93089o0 : Shape 93089:=primeShape curve93089a0 (by
  constructor
  · change Nat.Prime 93089;norm_num
  · decide +kernel) no93089a0
theorem viaConic93089 : PowerfulEuclid.Cube.Primitive.SquareGoal 93089:=squareGoal (by decide +kernel) (clearNorm 93089 93089 (by norm_num) (by decide) (by decide) [shape93089o0] (by decide +kernel))
private def curve93169a0 : Chart := ⟨93169,28240865,3347172,34620880121938379,5167294937448464,178600113907032287781,-8039929935008531,-1199989402472877,2285990,-94813508510965137573535399,-1563111,64831446376442253534663971,248584,11,10⟩
private def box93169a0 := curve93169a0.asBox
private theorem pass93169a0 : window curve93169a0 box93169a0 qs29 0 11=true := by decide +kernel
private theorem no93169a0 {u v:ℤ} : ¬ Parameters curve93169a0 u v := by
  apply misses (b:=box93169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93169a0
private def shape93169o0 : Shape 93169:=primeShape curve93169a0 (by
  constructor
  · change Nat.Prime 93169;norm_num
  · decide +kernel) no93169a0
theorem viaConic93169 : PowerfulEuclid.Cube.Primitive.SquareGoal 93169:=squareGoal (by decide +kernel) (clearNorm 93169 93169 (by norm_num) (by decide) (by decide) [shape93169o0] (by decide +kernel))
private def curve93281a0 : Chart := ⟨93281,28138385,4461104,23074236350056809,2403612888345680,119683102241820800815,3839206701289318,399925118571449,-621309,-12372419608560934565019058,3352048,66750915251569611234994187,248361,29,3⟩
private def box93281a0 := curve93281a0.asBox
private theorem pass93281a0 : window curve93281a0 box93281a0 qs29 0 4=true := by decide +kernel
private theorem no93281a0 {u v:ℤ} : ¬ Parameters curve93281a0 u v := by
  apply misses (b:=box93281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93281a0
private def shape93281o0 : Shape 93281:=primeShape curve93281a0 (by
  constructor
  · change Nat.Prime 93281;norm_num
  · decide +kernel) no93281a0
theorem viaConic93281 : PowerfulEuclid.Cube.Primitive.SquareGoal 93281:=squareGoal (by decide +kernel) (clearNorm 93281 93281 (by norm_num) (by decide) (by decide) [shape93281o0] (by decide +kernel))
private def curve93329a0 : Chart := ⟨93329,28510792,241945,131819508937089426959,393409303676676,703856813928809142519140,-37588332168194786408,-112180660540273,-98379087,19745151654547698065879570689364,-26310221,5280586754272944118240943466189,248265,15,6⟩
private def box93329a0 := curve93329a0.asBox
private theorem pass93329a0 : window curve93329a0 box93329a0 qs29 0 7=true := by decide +kernel
private theorem no93329a0 {u v:ℤ} : ¬ Parameters curve93329a0 u v := by
  apply misses (b:=box93329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93329a0
private def shape93329o0 : Shape 93329:=primeShape curve93329a0 (by
  constructor
  · change Nat.Prime 93329;norm_num
  · decide +kernel) no93329a0
theorem viaConic93329 : PowerfulEuclid.Cube.Primitive.SquareGoal 93329:=squareGoal (by decide +kernel) (clearNorm 93329 93329 (by norm_num) (by decide) (by decide) [shape93329o0] (by decide +kernel))
private def shape93361o0 : Shape 93361:=badShape 93361 89 10048841 26697960 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve93361a0 : Chart := ⟨93361,15393609,24016600,11564528303996855385097892023937893870811,57679097882736113573568421249585804320,45018045879442104378145839561891857347551183,1388368281060934350401981891966561355412,6924608412512861204790048861874347731,289773394178968406,1566108717448468236296254879911893741318038813002096255372271,-1681565426321528351,-9088185202729818104203069188804374592002549383281259091697387,248201,17,10⟩
private def box93361a0 := curve93361a0.asBox
private theorem pass93361a0 : window curve93361a0 box93361a0 qs29 0 11=true := by decide +kernel
private theorem no93361a0 {u v:ℤ} : ¬ Parameters curve93361a0 u v := by
  apply misses (b:=box93361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93361a0
private def curve93361a1 : Chart := ⟨93361,15393609,24016600,2042388188048785018759309676785831204485108606378322063828350619,10186589985887731206717871431427212034196722220957544187615200,7950546942881677923034184128780099232476492579828963777024971557007,-983364764264696223913100736080498937248939439921488495517912526,-4904617897199830533040129249434056787060587878834207134123821,28396366719877184149224537126,-108701649630171181419976638400208542892682620534025767323845722139265303164412381097353174619569,-591248183637794428019457151567,2263305497364298344798759891189449212595511050973624626393816060453113446890112867181883464950997,248201,15,11⟩
private def box93361a1 := curve93361a1.asBox
private theorem pass93361a1 : window curve93361a1 box93361a1 qs29 0 12=true := by decide +kernel
private theorem no93361a1 {u v:ℤ} : ¬ Parameters curve93361a1 u v := by
  apply misses (b:=box93361a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93361a1
private def shape93361o1 : Shape 93361:=doubleShape curve93361a0 curve93361a1 89 1049 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no93361a0 no93361a1
theorem viaConic93361 : PowerfulEuclid.Cube.Primitive.SquareGoal 93361:=squareGoal (by decide +kernel) (clearNorm 93361 89 (by norm_num) (by decide) (by decide) [shape93361o0,shape93361o1] (by decide +kernel))
private def curve93377a0 : Chart := ⟨93377,27218032,8564897,11524880360086,3518743761,60120562619013974,-5353468179301,-1634505710,-7450,208054976789903335133,-139197,3887332698553580475236,248169,43,2⟩
private def box93377a0 := curve93377a0.asBox
private theorem pass93377a0 : window curve93377a0 box93377a0 qs29 0 3=true := by decide +kernel
private theorem no93377a0 {u v:ℤ} : ¬ Parameters curve93377a0 u v := by
  apply misses (b:=box93377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass93377a0
private def shape93377o0 : Shape 93377:=primeShape curve93377a0 (by
  constructor
  · change Nat.Prime 93377;norm_num
  · decide +kernel) no93377a0
theorem viaConic93377 : PowerfulEuclid.Cube.Primitive.SquareGoal 93377:=squareGoal (by decide +kernel) (clearNorm 93377 93377 (by norm_num) (by decide) (by decide) [shape93377o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,109,0,3,5,13,3,163,0,3,7,11,3,0,5,3,31,7,3,5,0,3,11,0,3,0,0,3,29,5,3]
private def accepted : List ℕ:=[92993,93089,93169,93281,93329,93361,93377]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5809+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5809 {b : ℕ} (lo : 92945≤b) (hi : b<93457) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5809,by omega⟩
  have eq : 16*(5809+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic92993
  · exact viaConic93089
  · exact viaConic93169
  · exact viaConic93281
  · exact viaConic93329
  · exact viaConic93361
  · exact viaConic93377
#print axioms conicRange5809
end PrimeQuartic191889.AllSmall
