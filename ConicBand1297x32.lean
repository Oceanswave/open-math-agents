import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve20753a0 : Chart := ⟨20753,2975884,286639,480181029052603,20561375812500,824161847184225434,-21729861558404,-930473764733,-32033,1194708850740382347592,799300,-29810844578927593744897,766686,48,20⟩
private def box20753a0 := curve20753a0.asBox
private theorem pass20753a0 : window curve20753a0 box20753a0 qs29 0 21=true := by decide +kernel
private theorem no20753a0 {u v:ℤ} : ¬ Parameters curve20753a0 u v := by
  apply misses (b:=box20753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20753a0
private def shape20753o0 : Shape 20753:=primeShape curve20753a0 (by
  constructor
  · change Nat.Prime 20753;norm_num
  · decide +kernel) no20753a0
theorem viaConic20753 : PowerfulEuclid.Cube.Primitive.SquareGoal 20753:=squareGoal (by decide +kernel) (clearNorm 20753 20753 (by norm_num) (by decide) (by decide) [shape20753o0] (by decide +kernel))
private def curve20849a0 : Chart := ⟨20849,2752607,1218940,1743027872962824628291892,181809912005900642886227,2738479844672560245906186395,447644226915030803264405,46692401634994954511908,4961452139,3489369904811447217885821047922855208,69616249047,48960835961912801815064448590516174725,764037,89,14⟩
private def box20849a0 := curve20849a0.asBox
private theorem pass20849a0 : window curve20849a0 box20849a0 qs29 0 15=true := by decide +kernel
private theorem no20849a0 {u v:ℤ} : ¬ Parameters curve20849a0 u v := by
  apply misses (b:=box20849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20849a0
private def shape20849o0 : Shape 20849:=primeShape curve20849a0 (by
  constructor
  · change Nat.Prime 20849;norm_num
  · decide +kernel) no20849a0
theorem viaConic20849 : PowerfulEuclid.Cube.Primitive.SquareGoal 20849:=squareGoal (by decide +kernel) (clearNorm 20849 20849 (by norm_num) (by decide) (by decide) [shape20849o0] (by decide +kernel))
private def curve20897a0 : Chart := ⟨20897,2601263,1535848,1224,49,1925273,-25,-1,0,1,1,-39324,762720,46,29⟩
private def box20897a0 := curve20897a0.asBox
private theorem pass20897a0 : window curve20897a0 box20897a0 qs29 0 30=true := by decide +kernel
private theorem no20897a0 {u v:ℤ} : ¬ Parameters curve20897a0 u v := by
  apply misses (b:=box20897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20897a0
private def shape20897o0 : Shape 20897:=primeShape curve20897a0 (by
  constructor
  · change Nat.Prime 20897;norm_num
  · decide +kernel) no20897a0
theorem viaConic20897 : PowerfulEuclid.Cube.Primitive.SquareGoal 20897:=squareGoal (by decide +kernel) (clearNorm 20897 20897 (by norm_num) (by decide) (by decide) [shape20897o0] (by decide +kernel))
private def curve20929a0 : Chart := ⟨20929,2702492,1365255,6374281574718053,1035761877789002,9427592142641637900,-2851141731436754,-463284195870519,640533,-2701032799606784932977907,1727231,-7283477328252606417737046,761845,38,37⟩
private def box20929a0 := curve20929a0.asBox
private theorem pass20929a0 : window curve20929a0 box20929a0 qs29 0 38=true := by decide +kernel
private theorem no20929a0 {u v:ℤ} : ¬ Parameters curve20929a0 u v := by
  apply misses (b:=box20929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤37 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass20929a0
private def shape20929o0 : Shape 20929:=primeShape curve20929a0 (by
  constructor
  · change Nat.Prime 20929;norm_num
  · decide +kernel) no20929a0
theorem viaConic20929 : PowerfulEuclid.Cube.Primitive.SquareGoal 20929:=squareGoal (by decide +kernel) (clearNorm 20929 20929 (by norm_num) (by decide) (by decide) [shape20929o0] (by decide +kernel))
private def curve21089a0 : Chart := ⟨21089,3020785,504088,35157346503839300029,23793844628798292240,34354500734702563583285,5529425920787572239,3742213628986531909,-62451219,-337433748194015006841411977485,19841189,107205061488004908592364675414,757506,87,30⟩
private def box21089a0 := curve21089a0.asBox
private theorem pass21089a0 : window curve21089a0 box21089a0 qs29 0 31=true := by decide +kernel
private theorem no21089a0 {u v:ℤ} : ¬ Parameters curve21089a0 u v := by
  apply misses (b:=box21089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21089a0
private def shape21089o0 : Shape 21089:=primeShape curve21089a0 (by
  constructor
  · change Nat.Prime 21089;norm_num
  · decide +kernel) no21089a0
theorem viaConic21089 : PowerfulEuclid.Cube.Primitive.SquareGoal 21089:=squareGoal (by decide +kernel) (clearNorm 21089 21089 (by norm_num) (by decide) (by decide) [shape21089o0] (by decide +kernel))
private def curve21121a0 : Chart := ⟨21121,2105180,2233881,413382558624110,3415922882531,594483442739002440,-161219279230921,-1332210596555,-200570,46501885672507421534653,-421343,97687809816579221776314,756645,49,29⟩
private def box21121a0 := curve21121a0.asBox
private theorem pass21121a0 : window curve21121a0 box21121a0 qs29 0 30=true := by decide +kernel
private theorem no21121a0 {u v:ℤ} : ¬ Parameters curve21121a0 u v := by
  apply misses (b:=box21121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21121a0
private def shape21121o0 : Shape 21121:=primeShape curve21121a0 (by
  constructor
  · change Nat.Prime 21121;norm_num
  · decide +kernel) no21121a0
theorem viaConic21121 : PowerfulEuclid.Cube.Primitive.SquareGoal 21121:=squareGoal (by decide +kernel) (clearNorm 21121 21121 (by norm_num) (by decide) (by decide) [shape21121o0] (by decide +kernel))
private def curve21169a0 : Chart := ⟨21169,2985985,755172,1232041583993,35316995,2128952778442740,-377646003536,-10825383,19127,-12481661865794498979,15255,-9954919839111992572,755358,43,24⟩
private def box21169a0 := curve21169a0.asBox
private theorem pass21169a0 : window curve21169a0 box21169a0 qs29 0 25=true := by decide +kernel
private theorem no21169a0 {u v:ℤ} : ¬ Parameters curve21169a0 u v := by
  apply misses (b:=box21169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass21169a0
private def shape21169o0 : Shape 21169:=primeShape curve21169a0 (by
  constructor
  · change Nat.Prime 21169;norm_num
  · decide +kernel) no21169a0
theorem viaConic21169 : PowerfulEuclid.Cube.Primitive.SquareGoal 21169:=squareGoal (by decide +kernel) (clearNorm 21169 21169 (by norm_num) (by decide) (by decide) [shape21169o0] (by decide +kernel))
private def shape21233o0 : Shape 21233:=badShape 21233 17 1426399 2745556 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape21233o1 : Shape 21233:=badShape 21233 17 1695764 2587871 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic21233 : PowerfulEuclid.Cube.Primitive.SquareGoal 21233:=squareGoal (by decide +kernel) (clearNorm 21233 17 (by norm_num) (by decide) (by decide) [shape21233o0,shape21233o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,11,3,83,0,3,7,0,3,0,5,3,11,7,3,5,53,3,13,0,3,0,23,3,0,5,3,7,0,3]
private def accepted : List ℕ:=[20753,20849,20897,20929,21089,21121,21169,21233]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1297+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1297 {b : ℕ} (lo : 20753≤b) (hi : b<21265) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1297,by omega⟩
  have eq : 16*(1297+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic20753
  · exact viaConic20849
  · exact viaConic20897
  · exact viaConic20929
  · exact viaConic21089
  · exact viaConic21121
  · exact viaConic21169
  · exact viaConic21233
#print axioms conicRange1297
end PrimeQuartic191889.AllSmall
