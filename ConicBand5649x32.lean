import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve90401a0 : Chart := ⟨90401,27179849,208780,2630906869739850297,108274078474000,13716043605253615339979,1264595502676816904,52043998314633,681709,4494424018757607970085658414,-76235618,-502612100799651810084956604839,254271,33,2⟩
private def box90401a0 := curve90401a0.asBox
private theorem pass90401a0 : window curve90401a0 box90401a0 qs29 0 3=true := by decide +kernel
private theorem no90401a0 {u v:ℤ} : ¬ Parameters curve90401a0 u v := by
  apply misses (b:=box90401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90401a0
private def shape90401o0 : Shape 90401:=primeShape curve90401a0 (by
  constructor
  · change Nat.Prime 90401;norm_num
  · decide +kernel) no90401a0
theorem viaConic90401 : PowerfulEuclid.Cube.Primitive.SquareGoal 90401:=squareGoal (by decide +kernel) (clearNorm 90401 90401 (by norm_num) (by decide) (by decide) [shape90401o0] (by decide +kernel))
private def curve90481a0 : Chart := ⟨90481,25531740,9427679,8398159856429,9181041012,42417854605334286,706400693539,772251761,27627,98571055441305059257,-7438,-26538223852478627095,254103,16,8⟩
private def box90481a0 := curve90481a0.asBox
private theorem pass90481a0 : window curve90481a0 box90481a0 qs29 0 9=true := by decide +kernel
private theorem no90481a0 {u v:ℤ} : ¬ Parameters curve90481a0 u v := by
  apply misses (b:=box90481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90481a0
private def shape90481o0 : Shape 90481:=primeShape curve90481a0 (by
  constructor
  · change Nat.Prime 90481;norm_num
  · decide +kernel) no90481a0
theorem viaConic90481 : PowerfulEuclid.Cube.Primitive.SquareGoal 90481:=squareGoal (by decide +kernel) (clearNorm 90481 90481 (by norm_num) (by decide) (by decide) [shape90481o0] (by decide +kernel))
private def curve90529a0 : Chart := ⟨90529,26523900,6197833,4577243,731250,22361431560,-1008671,-161143,16,-78843364997,13,-64060234060,254002,20,6⟩
private def box90529a0 := curve90529a0.asBox
private theorem pass90529a0 : window curve90529a0 box90529a0 qs29 0 7=true := by decide +kernel
private theorem no90529a0 {u v:ℤ} : ¬ Parameters curve90529a0 u v := by
  apply misses (b:=box90529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90529a0
private def shape90529o0 : Shape 90529:=primeShape curve90529a0 (by
  constructor
  · change Nat.Prime 90529;norm_num
  · decide +kernel) no90529a0
theorem viaConic90529 : PowerfulEuclid.Cube.Primitive.SquareGoal 90529:=squareGoal (by decide +kernel) (clearNorm 90529 90529 (by norm_num) (by decide) (by decide) [shape90529o0] (by decide +kernel))
private def curve90641a0 : Chart := ⟨90641,23248136,14290265,361450223363560585745,568652366991147292,1741091659404709155745036,-39559411458508144153,-62236931971765515,102363427,-19505980085635470530577896049898,236860616,-45135245997257890763295051604347,253766,25,5⟩
private def box90641a0 := curve90641a0.asBox
private theorem pass90641a0 : window curve90641a0 box90641a0 qs29 0 6=true := by decide +kernel
private theorem no90641a0 {u v:ℤ} : ¬ Parameters curve90641a0 u v := by
  apply misses (b:=box90641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90641a0
private def shape90641o0 : Shape 90641:=primeShape curve90641a0 (by
  constructor
  · change Nat.Prime 90641;norm_num
  · decide +kernel) no90641a0
theorem viaConic90641 : PowerfulEuclid.Cube.Primitive.SquareGoal 90641:=squareGoal (by decide +kernel) (clearNorm 90641 90641 (by norm_num) (by decide) (by decide) [shape90641o0] (by decide +kernel))
private def shape90721o0 : Shape 90721:=badShape 90721 257 1747944 27269135 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve90721a0 : Chart := ⟨90721,24739569,11602360,90217520693717836231265971876703291439,51524500022999705859239919075374459800,166785025485870224600099861241627758778057,241562465237095586920660985821191032,137959734982290228953604526678633359,7354124406631064,3284177286936389614493291337376908493212077437798168281,-14308328889217881,-6389759834578571889557511131661315124075986434829191290,253598,222,1⟩
private def box90721a0 := curve90721a0.asBox
private theorem pass90721a0 : window curve90721a0 box90721a0 qs29 0 2=true := by decide +kernel
private theorem no90721a0 {u v:ℤ} : ¬ Parameters curve90721a0 u v := by
  apply misses (b:=box90721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90721a0
private def curve90721a1 : Chart := ⟨90721,24739569,11602360,1070181758380378687235156662546192806179738252153122033255424507,611195914167072872157935266232155306244442030655497494253485100,1978443770938318178592833812450003940461176364810617334245045981141,-180114310518790775314081692732873001339399328886906318490217052,-102865826117899861798889626237571035197689462468903667322096957,75154985251392081840797544673,-25024890256177772103906198916764223228822647510263177233404259234099731491383953521066177366558,-480090851947285194907253016238,159859267389759290482834366022506570311704041742668151325523248584832453839281185668131321569285,253598,57,7⟩
private def box90721a1 := curve90721a1.asBox
private theorem pass90721a1 : window curve90721a1 box90721a1 qs29 0 8=true := by decide +kernel
private theorem no90721a1 {u v:ℤ} : ¬ Parameters curve90721a1 u v := by
  apply misses (b:=box90721a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90721a1
private def shape90721o1 : Shape 90721:=doubleShape curve90721a0 curve90721a1 257 353 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no90721a0 no90721a1
theorem viaConic90721 : PowerfulEuclid.Cube.Primitive.SquareGoal 90721:=squareGoal (by decide +kernel) (clearNorm 90721 257 (by norm_num) (by decide) (by decide) [shape90721o0,shape90721o1] (by decide +kernel))
private def curve90833a0 : Chart := ⟨90833,16352399,21955156,3793740741432540,348696582351509,13239173912327698069,-1466355241852169,-134778071617513,424843,-2174006817083820460117625,-22420,114727635477150982164793,253364,23,8⟩
private def box90833a0 := curve90833a0.asBox
private theorem pass90833a0 : window curve90833a0 box90833a0 qs29 0 9=true := by decide +kernel
private theorem no90833a0 {u v:ℤ} : ¬ Parameters curve90833a0 u v := by
  apply misses (b:=box90833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass90833a0
private def shape90833o0 : Shape 90833:=primeShape curve90833a0 (by
  constructor
  · change Nat.Prime 90833;norm_num
  · decide +kernel) no90833a0
theorem viaConic90833 : PowerfulEuclid.Cube.Primitive.SquareGoal 90833:=squareGoal (by decide +kernel) (clearNorm 90833 90833 (by norm_num) (by decide) (by decide) [shape90833o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,7,151,3,0,11,3,0,5,3,53,73,3,5,0,3,11,23,3,0,31,3,7,5,3,197,0,3,5,7]
private def accepted : List ℕ:=[90401,90481,90529,90641,90721,90833]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5649+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5649 {b : ℕ} (lo : 90385≤b) (hi : b<90897) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5649,by omega⟩
  have eq : 16*(5649+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic90401
  · exact viaConic90481
  · exact viaConic90529
  · exact viaConic90641
  · exact viaConic90721
  · exact viaConic90833
#print axioms conicRange5649
end PrimeQuartic191889.AllSmall
