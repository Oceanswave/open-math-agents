import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve19249a0 : Chart := ⟨19249,2045655,1716832,11778266007843793,3971755188817,16841260231861451896,-4302789171666971,-1450945768042,2152564,-13243396077811206931545237,-1092573,6721926494600125148808200,811189,43,36⟩
private def box19249a0 := curve19249a0.asBox
private theorem pass19249a0 : window curve19249a0 box19249a0 qs29 0 37=true := by decide +kernel
private theorem no19249a0 {u v:ℤ} : ¬ Parameters curve19249a0 u v := by
  apply misses (b:=box19249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19249a0
private def shape19249o0 : Shape 19249:=primeShape curve19249a0 (by
  constructor
  · change Nat.Prime 19249;norm_num
  · decide +kernel) no19249a0
theorem viaConic19249 : PowerfulEuclid.Cube.Primitive.SquareGoal 19249:=squareGoal (by decide +kernel) (clearNorm 19249 19249 (by norm_num) (by decide) (by decide) [shape19249o0] (by decide +kernel))
private def curve19441a0 : Chart := ⟨19441,2709289,86760,191437292097894475,1138415464878461,315038628623664097416,39572653681478684,235325732220647,7541753,491139365553107584604051892,5130747,334128129944524844606351525,805173,40,25⟩
private def box19441a0 := curve19441a0.asBox
private theorem pass19441a0 : window curve19441a0 box19441a0 qs29 0 26=true := by decide +kernel
private theorem no19441a0 {u v:ℤ} : ¬ Parameters curve19441a0 u v := by
  apply misses (b:=box19441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19441a0
private def shape19441o0 : Shape 19441:=primeShape curve19441a0 (by
  constructor
  · change Nat.Prime 19441;norm_num
  · decide +kernel) no19441a0
theorem viaConic19441 : PowerfulEuclid.Cube.Primitive.SquareGoal 19441:=squareGoal (by decide +kernel) (clearNorm 19441 19441 (by norm_num) (by decide) (by decide) [shape19441o0] (by decide +kernel))
private def curve19457a0 : Chart := ⟨19457,2123368,1690337,20786989309733,745574040772,29392689471263104,3643019881147,130665437545,-68315,-351904927260089459414,65189,335802244062914027223,804676,55,28⟩
private def box19457a0 := curve19457a0.asBox
private theorem pass19457a0 : window curve19457a0 box19457a0 qs29 0 29=true := by decide +kernel
private theorem no19457a0 {u v:ℤ} : ¬ Parameters curve19457a0 u v := by
  apply misses (b:=box19457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19457a0
private def shape19457o0 : Shape 19457:=primeShape curve19457a0 (by
  constructor
  · change Nat.Prime 19457;norm_num
  · decide +kernel) no19457a0
theorem viaConic19457 : PowerfulEuclid.Cube.Primitive.SquareGoal 19457:=squareGoal (by decide +kernel) (clearNorm 19457 19457 (by norm_num) (by decide) (by decide) [shape19457o0] (by decide +kernel))
private def curve19489a0 : Chart := ⟨19489,2264212,1508535,4525657,410758,6354841860,-460666,-41811,-23,14877744899,54,-34930357589,803685,48,34⟩
private def box19489a0 := curve19489a0.asBox
private theorem pass19489a0 : window curve19489a0 box19489a0 qs29 0 35=true := by decide +kernel
private theorem no19489a0 {u v:ℤ} : ¬ Parameters curve19489a0 u v := by
  apply misses (b:=box19489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19489a0
private def shape19489o0 : Shape 19489:=primeShape curve19489a0 (by
  constructor
  · change Nat.Prime 19489;norm_num
  · decide +kernel) no19489a0
theorem viaConic19489 : PowerfulEuclid.Cube.Primitive.SquareGoal 19489:=squareGoal (by decide +kernel) (clearNorm 19489 19489 (by norm_num) (by decide) (by decide) [shape19489o0] (by decide +kernel))
private def curve19553a0 : Chart := ⟨19553,2249129,1554644,29940697555625381265,4663791975399424,44897517277712323468579,1953280083351733106,304257840403313,3191244,9347273387503459028361339367,170397331,499100174526898655101466867379,801711,51,29⟩
private def box19553a0 := curve19553a0.asBox
private theorem pass19553a0 : window curve19553a0 box19553a0 qs29 0 30=true := by decide +kernel
private theorem no19553a0 {u v:ℤ} : ¬ Parameters curve19553a0 u v := by
  apply misses (b:=box19553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19553a0
private def shape19553o0 : Shape 19553:=primeShape curve19553a0 (by
  constructor
  · change Nat.Prime 19553;norm_num
  · decide +kernel) no19553a0
theorem viaConic19553 : PowerfulEuclid.Cube.Primitive.SquareGoal 19553:=squareGoal (by decide +kernel) (clearNorm 19553 19553 (by norm_num) (by decide) (by decide) [shape19553o0] (by decide +kernel))
private def curve19601a0 : Chart := ⟨19601,2743580,58799,140109165250611049237761743333247857637877103,129581514990679109045893952026214135334023884,75196676585048593889968822299535648720701287762,53330523813059212836403309959989403444740871,49323326269068344236253447197238386935204155,-110589542496927569376,-3165351997083214858307966954754820474062258662791052455298419836415,53797075855393056449,1539808174003763188407801259479819332825354891979306196710911074086,800238,114,50⟩
private def box19601a0 := curve19601a0.asBox
private theorem pass19601a0 : window curve19601a0 box19601a0 qs29 0 51=true := by decide +kernel
private theorem no19601a0 {u v:ℤ} : ¬ Parameters curve19601a0 u v := by
  apply misses (b:=box19601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤50 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19601a0
private def curve19601a1 : Chart := ⟨19601,2743580,58799,3057070626258722217999201727266130189543429514546654591832639,2827365664512282826417856369266020880849564104562458706884140,1640731718820539041017664946864620473328127434474490927978737310,-183356360500477724478593147980690591245299655089949264017408,-169579163005281838459995069545819450815062982606455587488321,-19230269804060686839685743251,1892402265382601373682614909683095350483813167706564888723762766766970194918295927725844489,-10417826458080569678603322981,1025191980690332734790198953099057661297889571331426017478959576466045145599470995179680708,800238,99,59⟩
private def box19601a1 := curve19601a1.asBox
private theorem pass19601a1 : window curve19601a1 box19601a1 qs29 0 60=true := by decide +kernel
private theorem no19601a1 {u v:ℤ} : ¬ Parameters curve19601a1 u v := by
  apply misses (b:=box19601a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤59 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19601a1
private def shape19601o0 : Shape 19601:=doubleShape curve19601a0 curve19601a1 17 1153 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no19601a0 no19601a1
private def shape19601o1 : Shape 19601:=badShape 19601 17 334924 2723695 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic19601 : PowerfulEuclid.Cube.Primitive.SquareGoal 19601:=squareGoal (by decide +kernel) (clearNorm 19601 17 (by norm_num) (by decide) (by decide) [shape19601o0,shape19601o1] (by decide +kernel))
private def curve19681a0 : Chart := ⟨19681,2709980,528471,7338337277710896,1720307343613027,11161207193833175414,-3435360342729019,-805342600360447,436603,-2281248074698061813678334,-2699520,14104975922311371720443827,797798,50,28⟩
private def box19681a0 := curve19681a0.asBox
private theorem pass19681a0 : window curve19681a0 box19681a0 qs29 0 29=true := by decide +kernel
private theorem no19681a0 {u v:ℤ} : ¬ Parameters curve19681a0 u v := by
  apply misses (b:=box19681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19681a0
private def shape19681o0 : Shape 19681:=primeShape curve19681a0 (by
  constructor
  · change Nat.Prime 19681;norm_num
  · decide +kernel) no19681a0
theorem viaConic19681 : PowerfulEuclid.Cube.Primitive.SquareGoal 19681:=squareGoal (by decide +kernel) (clearNorm 19681 19681 (by norm_num) (by decide) (by decide) [shape19681o0] (by decide +kernel))
private def curve19697a0 : Chart := ⟨19697,2696033,610972,10453640665567149,4216165359994096,13886597958152175523,-3588007826480701,-1447116348586955,874266,-4167016933902254454181931,2336461,-11136281809428932778207512,797312,88,20⟩
private def box19697a0 := curve19697a0.asBox
private theorem pass19697a0 : window curve19697a0 box19697a0 qs29 0 21=true := by decide +kernel
private theorem no19697a0 {u v:ℤ} : ¬ Parameters curve19697a0 u v := by
  apply misses (b:=box19697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass19697a0
private def shape19697o0 : Shape 19697:=primeShape curve19697a0 (by
  constructor
  · change Nat.Prime 19697;norm_num
  · decide +kernel) no19697a0
theorem viaConic19697 : PowerfulEuclid.Cube.Primitive.SquareGoal 19697:=squareGoal (by decide +kernel) (clearNorm 19697 19697 (by norm_num) (by decide) (by decide) [shape19697o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,3,0,5,3,23,7,3,5,19,3,11,13,3,0,0,3,0,5,3,7,0,3,5,0,3,29,7,3,0,0,3]
private def accepted : List ℕ:=[19249,19441,19457,19489,19553,19601,19681,19697]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1201+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1201 {b : ℕ} (lo : 19217≤b) (hi : b<19729) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1201,by omega⟩
  have eq : 16*(1201+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic19249
  · exact viaConic19441
  · exact viaConic19457
  · exact viaConic19489
  · exact viaConic19553
  · exact viaConic19601
  · exact viaConic19681
  · exact viaConic19697
#print axioms conicRange1201
end PrimeQuartic191889.AllSmall
