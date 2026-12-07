import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape81217o0 : Shape 81217:=badShape 81217 241 15746148 16964153 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape81217o1 : Shape 81217:=badShape 81217 241 15867577 16850628 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic81217 : PowerfulEuclid.Cube.Primitive.SquareGoal 81217:=squareGoal (by decide +kernel) (clearNorm 81217 241 (by norm_num) (by decide) (by decide) [shape81217o0,shape81217o1] (by decide +kernel))
private def curve81233a0 : Chart := ⟨81233,19988111,11683996,14778017125017615,1774822250908003,60739879643034464356,-5140971002236732,-617424492667293,1435096,-30323817183885575444530179,380189,-8033456807993523111123217,275504,15,12⟩
private def box81233a0 := curve81233a0.asBox
private theorem pass81233a0 : window curve81233a0 box81233a0 qs29 0 13=true := by decide +kernel
private theorem no81233a0 {u v:ℤ} : ¬ Parameters curve81233a0 u v := by
  apply misses (b:=box81233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81233a0
private def shape81233o0 : Shape 81233:=primeShape curve81233a0 (by
  constructor
  · change Nat.Prime 81233;norm_num
  · decide +kernel) no81233a0
theorem viaConic81233 : PowerfulEuclid.Cube.Primitive.SquareGoal 81233:=squareGoal (by decide +kernel) (clearNorm 81233 81233 (by norm_num) (by decide) (by decide) [shape81233o0] (by decide +kernel))
private def curve81281a0 : Chart := ⟨81281,22373804,6033575,419702567823,9474372148,1972602005879090,-15118182826,-341278089,-7677,545492743518461000,8449,-600347556335479613,275382,13,11⟩
private def box81281a0 := curve81281a0.asBox
private theorem pass81281a0 : window curve81281a0 box81281a0 qs29 0 12=true := by decide +kernel
private theorem no81281a0 {u v:ℤ} : ¬ Parameters curve81281a0 u v := by
  apply misses (b:=box81281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81281a0
private def shape81281o0 : Shape 81281:=primeShape curve81281a0 (by
  constructor
  · change Nat.Prime 81281;norm_num
  · decide +kernel) no81281a0
theorem viaConic81281 : PowerfulEuclid.Cube.Primitive.SquareGoal 81281:=squareGoal (by decide +kernel) (clearNorm 81281 81281 (by norm_num) (by decide) (by decide) [shape81281o0] (by decide +kernel))
private def curve81409a0 : Chart := ⟨81409,22872448,4047615,25889079924979875623,26482695426911808,123792428326619588622320,1294004229665158030,1323674691980567,26047767,161169797496845596160769005363,-101761352,-629645393205691052156826469825,275057,21,6⟩
private def box81409a0 := curve81409a0.asBox
private theorem pass81409a0 : window curve81409a0 box81409a0 qs29 0 7=true := by decide +kernel
private theorem no81409a0 {u v:ℤ} : ¬ Parameters curve81409a0 u v := by
  apply misses (b:=box81409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81409a0
private def shape81409o0 : Shape 81409:=primeShape curve81409a0 (by
  constructor
  · change Nat.Prime 81409;norm_num
  · decide +kernel) no81409a0
theorem viaConic81409 : PowerfulEuclid.Cube.Primitive.SquareGoal 81409:=squareGoal (by decide +kernel) (clearNorm 81409 81409 (by norm_num) (by decide) (by decide) [shape81409o0] (by decide +kernel))
private def curve81457a0 : Chart := ⟨81457,22936212,3796993,60849499204828,23049052428987,249177092036347722,6903632337593,2615012215039,33761,954429954744759620105,150212,4246522092417873642819,274936,29,6⟩
private def box81457a0 := curve81457a0.asBox
private theorem pass81457a0 : window curve81457a0 box81457a0 qs29 0 7=true := by decide +kernel
private theorem no81457a0 {u v:ℤ} : ¬ Parameters curve81457a0 u v := by
  apply misses (b:=box81457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81457a0
private def shape81457o0 : Shape 81457:=primeShape curve81457a0 (by
  constructor
  · change Nat.Prime 81457;norm_num
  · decide +kernel) no81457a0
theorem viaConic81457 : PowerfulEuclid.Cube.Primitive.SquareGoal 81457:=squareGoal (by decide +kernel) (clearNorm 81457 81457 (by norm_num) (by decide) (by decide) [shape81457o0] (by decide +kernel))
private def curve81553a0 : Chart := ⟨81553,18651321,13947344,411006016414828975,15045921731038887,1724520222395504004276,602111076702,22041809053,-1925195,-4863752354353870068642,4197482,10604387067210329989151,274693,60,3⟩
private def box81553a0 := curve81553a0.asBox
private theorem pass81553a0 : window curve81553a0 box81553a0 qs29 0 4=true := by decide +kernel
private theorem no81553a0 {u v:ℤ} : ¬ Parameters curve81553a0 u v := by
  apply misses (b:=box81553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81553a0
private def shape81553o0 : Shape 81553:=primeShape curve81553a0 (by
  constructor
  · change Nat.Prime 81553;norm_num
  · decide +kernel) no81553a0
theorem viaConic81553 : PowerfulEuclid.Cube.Primitive.SquareGoal 81553:=squareGoal (by decide +kernel) (clearNorm 81553 81553 (by norm_num) (by decide) (by decide) [shape81553o0] (by decide +kernel))
private def curve81569a0 : Chart := ⟨81569,12858505,19426228,14022699795149,30432238704,50118404890050457,1211845550115,2629962389,-7994,-34623982546588335261,-119177,-516184934695366278634,274653,42,4⟩
private def box81569a0 := curve81569a0.asBox
private theorem pass81569a0 : window curve81569a0 box81569a0 qs29 0 5=true := by decide +kernel
private theorem no81569a0 {u v:ℤ} : ¬ Parameters curve81569a0 u v := by
  apply misses (b:=box81569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81569a0
private def shape81569o0 : Shape 81569:=primeShape curve81569a0 (by
  constructor
  · change Nat.Prime 81569;norm_num
  · decide +kernel) no81569a0
theorem viaConic81569 : PowerfulEuclid.Cube.Primitive.SquareGoal 81569:=squareGoal (by decide +kernel) (clearNorm 81569 81569 (by norm_num) (by decide) (by decide) [shape81569o0] (by decide +kernel))
private def curve81617a0 : Chart := ⟨81617,22727887,5207812,95615921413986770791290825933637386400658201944,1904720201823996760418162692220932523955420561,453660852434286619604685344461987721374230108164617,36412974317751392368222074003895633638904083975,725365888503312758876262496220451162673054429,-2868861553901698182658,-495640555753045493330952348574704458072327216636612890111247460259126425,2058095154667503167099,355568021351442452339888880694902269595881441185666089208991006407221953,274531,18,7⟩
private def box81617a0 := curve81617a0.asBox
private theorem pass81617a0 : window curve81617a0 box81617a0 qs29 0 8=true := by decide +kernel
private theorem no81617a0 {u v:ℤ} : ¬ Parameters curve81617a0 u v := by
  apply misses (b:=box81617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81617a0
private def curve81617a1 : Chart := ⟨81617,22727887,5207812,29194347540846044236122219421926679222752026361979962465846217,581566988714807170140363580417648606222344872679201846288597,138515975120494223089359973411190485893845896871680901445340029328,-2647708890361978494980806449770326028055628986690630095284180,-52743774602493335798252943471473307855530096773756105722827,9443663578483401036116571787,-118634725855864570881413616973926916515219880348742041237358949276944102112091386461646723406,-152011210840681034503323564454,1909619945186394569407319029718154959702594487342682672634119888425172356212139342634398005529,274531,23,6⟩
private def box81617a1 := curve81617a1.asBox
private theorem pass81617a1 : window curve81617a1 box81617a1 qs29 0 7=true := by decide +kernel
private theorem no81617a1 {u v:ℤ} : ¬ Parameters curve81617a1 u v := by
  apply misses (b:=box81617a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81617a1
private def shape81617o0 : Shape 81617:=doubleShape curve81617a0 curve81617a1 17 4801 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no81617a0 no81617a1
private def shape81617o1 : Shape 81617:=badShape 81617 17 7471217 22087532 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic81617 : PowerfulEuclid.Cube.Primitive.SquareGoal 81617:=squareGoal (by decide +kernel) (clearNorm 81617 17 (by norm_num) (by decide) (by decide) [shape81617o0,shape81617o1] (by decide +kernel))
private def curve81649a0 : Chart := ⟨81649,19222840,13221207,2115475008482496518,213424420868041653,8556431786242769644462,-14073858663207477,-1419872663363860,-15880071,903962508106102673920179425,-6523091,371322628278195065835956094,274451,15,12⟩
private def box81649a0 := curve81649a0.asBox
private theorem pass81649a0 : window curve81649a0 box81649a0 qs29 0 13=true := by decide +kernel
private theorem no81649a0 {u v:ℤ} : ¬ Parameters curve81649a0 u v := by
  apply misses (b:=box81649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass81649a0
private def shape81649o0 : Shape 81649:=primeShape curve81649a0 (by
  constructor
  · change Nat.Prime 81649;norm_num
  · decide +kernel) no81649a0
theorem viaConic81649 : PowerfulEuclid.Cube.Primitive.SquareGoal 81649:=squareGoal (by decide +kernel) (clearNorm 81649 81649 (by norm_num) (by decide) (by decide) [shape81649o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,5,3,0,0,3,5,0,3,31,167,3,7,19,3,0,5,3,0,7,3,5,11,3,0,0,3,13,0,3,0,5]
private def accepted : List ℕ:=[81217,81233,81281,81409,81457,81553,81569,81617,81649]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5073+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5073 {b : ℕ} (lo : 81169≤b) (hi : b<81681) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5073,by omega⟩
  have eq : 16*(5073+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic81217
  · exact viaConic81233
  · exact viaConic81281
  · exact viaConic81409
  · exact viaConic81457
  · exact viaConic81553
  · exact viaConic81569
  · exact viaConic81617
  · exact viaConic81649
#print axioms conicRange5073
end PrimeQuartic191889.AllSmall
