import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve124193a0 : Chart := ⟨124193,43309024,6314191,56093125239912307162945,2384313565349369232,369144280635448994405594512,8331817950188957378592,354155103280317121,-200715415,-11005429759489564259049449135836932,2983238107,163573970850326134474631837616393115,200380,8,8⟩
private def box124193a0 := curve124193a0.asBox
private theorem pass124193a0 : window curve124193a0 box124193a0 qs29 0 9=true := by decide +kernel
private theorem no124193a0 {u v:ℤ} : ¬ Parameters curve124193a0 u v := by
  apply misses (b:=box124193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124193a0
private def shape124193o0 : Shape 124193:=primeShape curve124193a0 (by
  constructor
  · change Nat.Prime 124193;norm_num
  · decide +kernel) no124193a0
theorem viaConic124193 : PowerfulEuclid.Cube.Primitive.SquareGoal 124193:=squareGoal (by decide +kernel) (clearNorm 124193 124193 (by norm_num) (by decide) (by decide) [shape124193o0] (by decide +kernel))
private def curve124337a0 : Chart := ⟨124337,41441983,14309908,1522004707,665577,9796492932556,676531146,295849,-296,-1288944270506209,-129,-561735847619260,200206,14,5⟩
private def box124337a0 := curve124337a0.asBox
private theorem pass124337a0 : window curve124337a0 box124337a0 qs29 0 6=true := by decide +kernel
private theorem no124337a0 {u v:ℤ} : ¬ Parameters curve124337a0 u v := by
  apply misses (b:=box124337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124337a0
private def shape124337o0 : Shape 124337:=primeShape curve124337a0 (by
  constructor
  · change Nat.Prime 124337;norm_num
  · decide +kernel) no124337a0
theorem viaConic124337 : PowerfulEuclid.Cube.Primitive.SquareGoal 124337:=squareGoal (by decide +kernel) (clearNorm 124337 124337 (by norm_num) (by decide) (by decide) [shape124337o0] (by decide +kernel))
private def curve124433a0 : Chart := ⟨124433,43055584,8537209,4754928041,18818000,31175556628552,-1313035047,-5196439,133,-1144980859570892,-937,8066519288856585,200090,10,7⟩
private def box124433a0 := curve124433a0.asBox
private theorem pass124433a0 : window curve124433a0 box124433a0 qs29 0 8=true := by decide +kernel
private theorem no124433a0 {u v:ℤ} : ¬ Parameters curve124433a0 u v := by
  apply misses (b:=box124433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124433a0
private def shape124433o0 : Shape 124433:=primeShape curve124433a0 (by
  constructor
  · change Nat.Prime 124433;norm_num
  · decide +kernel) no124433a0
theorem viaConic124433 : PowerfulEuclid.Cube.Primitive.SquareGoal 124433:=squareGoal (by decide +kernel) (clearNorm 124433 124433 (by norm_num) (by decide) (by decide) [shape124433o0] (by decide +kernel))
private def curve124513a0 : Chart := ⟨124513,30119796,31987241,21563167423851250,1356831842783319,109898214822553299912,3494264438907471,219871652648341,-1138152,-20269083753275173624480727,1392167,24792777697131700018338904,199994,11,9⟩
private def box124513a0 := curve124513a0.asBox
private theorem pass124513a0 : window curve124513a0 box124513a0 qs29 0 10=true := by decide +kernel
private theorem no124513a0 {u v:ℤ} : ¬ Parameters curve124513a0 u v := by
  apply misses (b:=box124513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124513a0
private def shape124513o0 : Shape 124513:=primeShape curve124513a0 (by
  constructor
  · change Nat.Prime 124513;norm_num
  · decide +kernel) no124513a0
theorem viaConic124513 : PowerfulEuclid.Cube.Primitive.SquareGoal 124513:=squareGoal (by decide +kernel) (clearNorm 124513 124513 (by norm_num) (by decide) (by decide) [shape124513o0] (by decide +kernel))
private def curve124529a0 : Chart := ⟨124529,42954208,9277175,2247627679892699425049431,50154468630116752943856,14655978616906625977039073440,1118026022855972698453152,24948082635136893381223,12267095990,89430184483647629031794012299708389403,9051053137,65984431235644679906905290937002947679,199974,12,5⟩
private def box124529a0 := curve124529a0.asBox
private theorem pass124529a0 : window curve124529a0 box124529a0 qs29 0 6=true := by decide +kernel
private theorem no124529a0 {u v:ℤ} : ¬ Parameters curve124529a0 u v := by
  apply misses (b:=box124529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124529a0
private def shape124529o0 : Shape 124529:=primeShape curve124529a0 (by
  constructor
  · change Nat.Prime 124529;norm_num
  · decide +kernel) no124529a0
theorem viaConic124529 : PowerfulEuclid.Cube.Primitive.SquareGoal 124529:=squareGoal (by decide +kernel) (clearNorm 124529 124529 (by norm_num) (by decide) (by decide) [shape124529o0] (by decide +kernel))
private def curve124561a0 : Chart := ⟨124561,28963665,33071516,453821361998612815841,10565398244446006320,2375879145814415536359255,-47088524498370034856,-1096266186936683359,-29394448,7246358261455858259991975494891,512807139,-126417895251041715397955529441926,199936,24,4⟩
private def box124561a0 := curve124561a0.asBox
private theorem pass124561a0 : window curve124561a0 box124561a0 qs29 0 5=true := by decide +kernel
private theorem no124561a0 {u v:ℤ} : ¬ Parameters curve124561a0 u v := by
  apply misses (b:=box124561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124561a0
private def shape124561o0 : Shape 124561:=primeShape curve124561a0 (by
  constructor
  · change Nat.Prime 124561;norm_num
  · decide +kernel) no124561a0
theorem viaConic124561 : PowerfulEuclid.Cube.Primitive.SquareGoal 124561:=squareGoal (by decide +kernel) (clearNorm 124561 124561 (by norm_num) (by decide) (by decide) [shape124561o0] (by decide +kernel))
private def curve124577a0 : Chart := ⟨124577,27552593,34266872,1628759821775162049,344434127538814976,5601515098483110606263,789117252197816227,166874764868863297,-4490934,-12187838034869607506009329213,10661953,28935218442175306151797974682,199917,13,11⟩
private def box124577a0 := curve124577a0.asBox
private theorem pass124577a0 : window curve124577a0 box124577a0 qs29 0 12=true := by decide +kernel
private theorem no124577a0 {u v:ℤ} : ¬ Parameters curve124577a0 u v := by
  apply misses (b:=box124577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124577a0
private def shape124577o0 : Shape 124577:=primeShape curve124577a0 (by
  constructor
  · change Nat.Prime 124577;norm_num
  · decide +kernel) no124577a0
theorem viaConic124577 : PowerfulEuclid.Cube.Primitive.SquareGoal 124577:=squareGoal (by decide +kernel) (clearNorm 124577 124577 (by norm_num) (by decide) (by decide) [shape124577o0] (by decide +kernel))
private def curve124673a0 : Chart := ⟨124673,43919201,2990104,2320262194648905,1800575383180393,8310883704315239884,-518868875758312,-402653858233583,-129017,239780963439391628083311,-494500,919039246151895952372147,199801,16,12⟩
private def box124673a0 := curve124673a0.asBox
private theorem pass124673a0 : window curve124673a0 box124673a0 qs29 0 13=true := by decide +kernel
private theorem no124673a0 {u v:ℤ} : ¬ Parameters curve124673a0 u v := by
  apply misses (b:=box124673a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass124673a0
private def shape124673o0 : Shape 124673:=primeShape curve124673a0 (by
  constructor
  · change Nat.Prime 124673;norm_num
  · decide +kernel) no124673a0
theorem viaConic124673 : PowerfulEuclid.Cube.Primitive.SquareGoal 124673:=squareGoal (by decide +kernel) (clearNorm 124673 124673 (by norm_num) (by decide) (by decide) [shape124673o0] (by decide +kernel))
private def ws : Array ℕ:=#[23,0,3,5,13,3,151,11,3,71,0,3,7,5,3,83,0,3,5,7,3,0,0,3,0,0,3,353,5,3,13,0]
private def accepted : List ℕ:=[124193,124337,124433,124513,124529,124561,124577,124673]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7761+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7761 {b : ℕ} (lo : 124177≤b) (hi : b<124689) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7761,by omega⟩
  have eq : 16*(7761+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic124193
  · exact viaConic124337
  · exact viaConic124433
  · exact viaConic124513
  · exact viaConic124529
  · exact viaConic124561
  · exact viaConic124577
  · exact viaConic124673
#print axioms conicRange7761
end PrimeQuartic191889.AllSmall
