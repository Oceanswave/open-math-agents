import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve144161a0 : Chart := ⟨144161,53782391,10171780,3060,169,22170707,851,47,0,1,1,6165774,179181,12,4⟩
private def box144161a0 := curve144161a0.asBox
private theorem pass144161a0 : window curve144161a0 box144161a0 qs29 0 5=true := by decide +kernel
private theorem no144161a0 {u v:ℤ} : ¬ Parameters curve144161a0 u v := by
  apply misses (b:=box144161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144161a0
private def shape144161o0 : Shape 144161:=primeShape curve144161a0 (by
  constructor
  · change Nat.Prime 144161;norm_num
  · decide +kernel) no144161a0
theorem viaConic144161 : PowerfulEuclid.Cube.Primitive.SquareGoal 144161:=squareGoal (by decide +kernel) (clearNorm 144161 144161 (by norm_num) (by decide) (by decide) [shape144161o0] (by decide +kernel))
private def curve144241a0 : Chart := ⟨144241,45273239,30843720,3240,121,21222949,-241,-9,0,1,1,-1578622,179106,14,5⟩
private def box144241a0 := curve144241a0.asBox
private theorem pass144241a0 : window curve144241a0 box144241a0 qs29 0 6=true := by decide +kernel
private theorem no144241a0 {u v:ℤ} : ¬ Parameters curve144241a0 u v := by
  apply misses (b:=box144241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144241a0
private def shape144241o0 : Shape 144241:=primeShape curve144241a0 (by
  constructor
  · change Nat.Prime 144241;norm_num
  · decide +kernel) no144241a0
theorem viaConic144241 : PowerfulEuclid.Cube.Primitive.SquareGoal 144241:=squareGoal (by decide +kernel) (clearNorm 144241 144241 (by norm_num) (by decide) (by decide) [shape144241o0] (by decide +kernel))
private def curve144289a0 : Chart := ⟨144289,21860100,50260663,386803496130143,4108198050,1808447299682249700,-131554169800656,-1397222593,69873,-42976344760348202600963,244609,-150450112568288373048516,179062,16,6⟩
private def box144289a0 := curve144289a0.asBox
private theorem pass144289a0 : window curve144289a0 box144289a0 qs29 0 7=true := by decide +kernel
private theorem no144289a0 {u v:ℤ} : ¬ Parameters curve144289a0 u v := by
  apply misses (b:=box144289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144289a0
private def shape144289o0 : Shape 144289:=primeShape curve144289a0 (by
  constructor
  · change Nat.Prime 144289;norm_num
  · decide +kernel) no144289a0
theorem viaConic144289 : PowerfulEuclid.Cube.Primitive.SquareGoal 144289:=squareGoal (by decide +kernel) (clearNorm 144289 144289 (by norm_num) (by decide) (by decide) [shape144289o0] (by decide +kernel))
private def shape144433o0 : Shape 144433:=badShape 144433 97 13703976 53152631 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve144433a0 : Chart := ⟨144433,50976809,20355984,376584806302392186630558663384942710523787,103815869443332513336988958024934767918680,2255718213006243864985301265293578316513158929,-112966179355755117971072496976763740944669,-31142207362694281824851407550758517706437,-771971969746949223,522362539097013177394029734358094976454629886817148124904605892,-14951559805842056048,10117122187999452084578132355686989584680083627600121855771459479,178928,22,3⟩
private def box144433a0 := curve144433a0.asBox
private theorem pass144433a0 : window curve144433a0 box144433a0 qs29 0 4=true := by decide +kernel
private theorem no144433a0 {u v:ℤ} : ¬ Parameters curve144433a0 u v := by
  apply misses (b:=box144433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144433a0
private def curve144433a1 : Chart := ⟨144433,50976809,20355984,12794511743297014253608877661196544658755303622553493057180696751,3527156004447828652213270872767448103890480666627025652437806020,76638283549609111353250674560071683297003187775252196636318567511957,2896106633089432911614281958244449412506169615256779191288742814,798390755768713077252517272177483639792035349514724620445091031,47756362920967098592687961722,828452941667866409721228946173940999057897772487900604967729137913723539151348022582514145381431,7759520772507756745820189584421,134608194944733176196074934936309271672870378995115523203403572780375819660149893576232690976079725,178928,63,1⟩
private def box144433a1 := curve144433a1.asBox
private theorem pass144433a1 : window curve144433a1 box144433a1 qs29 0 2=true := by decide +kernel
private theorem no144433a1 {u v:ℤ} : ¬ Parameters curve144433a1 u v := by
  apply misses (b:=box144433a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144433a1
private def shape144433o1 : Shape 144433:=doubleShape curve144433a0 curve144433a1 97 1489 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no144433a0 no144433a1
theorem viaConic144433 : PowerfulEuclid.Cube.Primitive.SquareGoal 144433:=squareGoal (by decide +kernel) (clearNorm 144433 97 (by norm_num) (by decide) (by decide) [shape144433o0,shape144433o1] (by decide +kernel))
private def curve144481a0 : Chart := ⟨144481,3898071,54779660,380,1,721973,-1,0,0,1,1,-1976,178883,123,1⟩
private def box144481a0 := curve144481a0.asBox
private theorem pass144481a0 : window curve144481a0 box144481a0 qs29 0 2=true := by decide +kernel
private theorem no144481a0 {u v:ℤ} : ¬ Parameters curve144481a0 u v := by
  apply misses (b:=box144481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144481a0
private def shape144481o0 : Shape 144481:=primeShape curve144481a0 (by
  constructor
  · change Nat.Prime 144481;norm_num
  · decide +kernel) no144481a0
theorem viaConic144481 : PowerfulEuclid.Cube.Primitive.SquareGoal 144481:=squareGoal (by decide +kernel) (clearNorm 144481 144481 (by norm_num) (by decide) (by decide) [shape144481o0] (by decide +kernel))
private def curve144497a0 : Chart := ⟨144497,43864832,33058807,499454177,43864832,3067464960208,233012144,20464417,-16,-22897206428543,-399,-570999085311791,178868,15,5⟩
private def box144497a0 := curve144497a0.asBox
private theorem pass144497a0 : window curve144497a0 box144497a0 qs29 0 6=true := by decide +kernel
private theorem no144497a0 {u v:ℤ} : ¬ Parameters curve144497a0 u v := by
  apply misses (b:=box144497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144497a0
private def shape144497o0 : Shape 144497:=primeShape curve144497a0 (by
  constructor
  · change Nat.Prime 144497;norm_num
  · decide +kernel) no144497a0
theorem viaConic144497 : PowerfulEuclid.Cube.Primitive.SquareGoal 144497:=squareGoal (by decide +kernel) (clearNorm 144497 144497 (by norm_num) (by decide) (by decide) [shape144497o0] (by decide +kernel))
private def curve144577a0 : Chart := ⟨144577,54790073,4479948,3223126793067542300619,709691491974759424,23857256522377441689538727,1545061015208731140365,340202768142402019,283084705,3237465504764184502829639486145436,-705355576,-8066717507373180420198519696154047,178794,12,4⟩
private def box144577a0 := curve144577a0.asBox
private theorem pass144577a0 : window curve144577a0 box144577a0 qs29 0 5=true := by decide +kernel
private theorem no144577a0 {u v:ℤ} : ¬ Parameters curve144577a0 u v := by
  apply misses (b:=box144577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144577a0
private def shape144577o0 : Shape 144577:=primeShape curve144577a0 (by
  constructor
  · change Nat.Prime 144577;norm_num
  · decide +kernel) no144577a0
theorem viaConic144577 : PowerfulEuclid.Cube.Primitive.SquareGoal 144577:=squareGoal (by decide +kernel) (clearNorm 144577 144577 (by norm_num) (by decide) (by decide) [shape144577o0] (by decide +kernel))
private def curve144593a0 : Chart := ⟨144593,52374449,16731484,23991500712504784221509,6461078845252736000,173612010269045150197258787,-10736507281989545991461,-2891416460472106611,-1565942745,121663765330504174955080585834463398,-281907652,21902426846264699120774031507376751,178779,9,6⟩
private def box144593a0 := curve144593a0.asBox
private theorem pass144593a0 : window curve144593a0 box144593a0 qs29 0 7=true := by decide +kernel
private theorem no144593a0 {u v:ℤ} : ¬ Parameters curve144593a0 u v := by
  apply misses (b:=box144593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass144593a0
private def shape144593o0 : Shape 144593:=primeShape curve144593a0 (by
  constructor
  · change Nat.Prime 144593;norm_num
  · decide +kernel) no144593a0
theorem viaConic144593 : PowerfulEuclid.Cube.Primitive.SquareGoal 144593:=squareGoal (by decide +kernel) (clearNorm 144593 144593 (by norm_num) (by decide) (by decide) [shape144593o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,7,13,3,0,181,3,0,5,3,37,11,3,5,197,3,0,29,3,0,0,3,7,5,3,0,0,3,5,7]
private def accepted : List ℕ:=[144161,144241,144289,144433,144481,144497,144577,144593]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9009+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9009 {b : ℕ} (lo : 144145≤b) (hi : b<144657) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9009,by omega⟩
  have eq : 16*(9009+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic144161
  · exact viaConic144241
  · exact viaConic144289
  · exact viaConic144433
  · exact viaConic144481
  · exact viaConic144497
  · exact viaConic144577
  · exact viaConic144593
#print axioms conicRange9009
end PrimeQuartic191889.AllSmall
