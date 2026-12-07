import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve116113a0 : Chart := ⟨116113,37437031,12803544,31632208,7378101,171595754057,11253139,2624755,-15,-915676296868,-143,-8729447363475,210750,28,3⟩
private def box116113a0 := curve116113a0.asBox
private theorem pass116113a0 : window curve116113a0 box116113a0 qs29 0 4=true := by decide +kernel
private theorem no116113a0 {u v:ℤ} : ¬ Parameters curve116113a0 u v := by
  apply misses (b:=box116113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116113a0
private def shape116113o0 : Shape 116113:=primeShape curve116113a0 (by
  constructor
  · change Nat.Prime 116113;norm_num
  · decide +kernel) no116113a0
theorem viaConic116113 : PowerfulEuclid.Cube.Primitive.SquareGoal 116113:=squareGoal (by decide +kernel) (clearNorm 116113 116113 (by norm_num) (by decide) (by decide) [shape116113o0] (by decide +kernel))
private def curve116161a0 : Chart := ⟨116161,34905960,18680959,2677855921542770403189746620814342932109,1264095558579372366012086572672475010230,8249695988805455426390599376086073938372450,320282615693699737845279661621177191846,151191043824096688668672241294832728409,-453844433295182456,-447807246839187539826628863244962221087529524929956384434581,-296691354174716045,-292744669157496952525923435540520935180234976118690673390974,210684,15,14⟩
private def box116161a0 := curve116161a0.asBox
private theorem pass116161a0 : window curve116161a0 box116161a0 qs29 0 15=true := by decide +kernel
private theorem no116161a0 {u v:ℤ} : ¬ Parameters curve116161a0 u v := by
  apply misses (b:=box116161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116161a0
private def curve116161a1 : Chart := ⟨116161,34905960,18680959,3395944991828890427793795712535255285787467842942162937883973,1603073170148539099513194749864751037192560682578303423195910,10461919758991009108654129454811468754598956187801519613674787790,-1473870989722282593849638424470210606609708867300772391700628,-695748325007943369309329412489589602549344003875180964003723,-13026679685236514561343872643,59148528262008302803152038463898870541538100936978530132142347699131895652345151688027198757,-1323635309232116515883621815,6010056467837873091303729210855433170805196609821905954337764784233262225431349620059024678,210684,17,12⟩
private def box116161a1 := curve116161a1.asBox
private theorem pass116161a1 : window curve116161a1 box116161a1 qs29 0 13=true := by decide +kernel
private theorem no116161a1 {u v:ℤ} : ¬ Parameters curve116161a1 u v := by
  apply misses (b:=box116161a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116161a1
private def shape116161o0 : Shape 116161:=doubleShape curve116161a0 curve116161a1 17 6833 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no116161a0 no116161a1
private def curve116161a2 : Chart := ⟨116161,32846175,22102784,448816067436282416756802947837167166001477976,180703705089988386430426135377683970527462175,1399518532380017603907426097483379167200582694545,-35729804921448522947919914593744702299543087,-14385643919409966355011784108187055957339074,-41206082101345168285,4590946440852995687213335560287955286343538946660944791192584886434,-319985609712136886176,35650969981059035294432108439714872160406102091519142421998464380661,210684,59,3⟩
private def box116161a2 := curve116161a2.asBox
private theorem pass116161a2 : window curve116161a2 box116161a2 qs29 0 4=true := by decide +kernel
private theorem no116161a2 {u v:ℤ} : ¬ Parameters curve116161a2 u v := by
  apply misses (b:=box116161a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116161a2
private def curve116161a3 : Chart := ⟨116161,32846175,22102784,509210114114942927633381831647910217253246877491105113742681,205019741814174508896498447755008690643811428423808352375175,1587841977003019139994889587134268526427895121069884075321743720,163750525224905422915143500601548408210511173330391810063557,65929739950073777764988041598332073796659979975890220472196,-781691209480682533279075700,-399142697060056840767983850037558602479576436487868595797952259591814664866987531856361013,-23920772345223108542799818923,-12214288038335579784950168106979758995145479456224447130690006765205930839627526140894241570,210684,65,3⟩
private def box116161a3 := curve116161a3.asBox
private theorem pass116161a3 : window curve116161a3 box116161a3 qs29 0 4=true := by decide +kernel
private theorem no116161a3 {u v:ℤ} : ¬ Parameters curve116161a3 u v := by
  apply misses (b:=box116161a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116161a3
private def shape116161o1 : Shape 116161:=doubleShape curve116161a2 curve116161a3 17 6833 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no116161a2 no116161a3
theorem viaConic116161 : PowerfulEuclid.Cube.Primitive.SquareGoal 116161:=squareGoal (by decide +kernel) (clearNorm 116161 17 (by norm_num) (by decide) (by decide) [shape116161o0,shape116161o1] (by decide +kernel))
private def curve116177a0 : Chart := ⟨116177,39594503,572168,2664,169,16713827,599,38,0,1,1,3758101,210662,13,5⟩
private def box116177a0 := curve116177a0.asBox
private theorem pass116177a0 : window curve116177a0 box116177a0 qs29 0 6=true := by decide +kernel
private theorem no116177a0 {u v:ℤ} : ¬ Parameters curve116177a0 u v := by
  apply misses (b:=box116177a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116177a0
private def shape116177o0 : Shape 116177:=primeShape curve116177a0 (by
  constructor
  · change Nat.Prime 116177;norm_num
  · decide +kernel) no116177a0
theorem viaConic116177 : PowerfulEuclid.Cube.Primitive.SquareGoal 116177:=squareGoal (by decide +kernel) (clearNorm 116177 116177 (by norm_num) (by decide) (by decide) [shape116177o0] (by decide +kernel))
private def curve116257a0 : Chart := ⟨116257,38240972,10436553,510786783,38240972,3084404810102,-192399047,-14404301,-14,16265322284899,437,-507710417035776,210554,14,6⟩
private def box116257a0 := curve116257a0.asBox
private theorem pass116257a0 : window curve116257a0 box116257a0 qs29 0 7=true := by decide +kernel
private theorem no116257a0 {u v:ℤ} : ¬ Parameters curve116257a0 u v := by
  apply misses (b:=box116257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116257a0
private def shape116257o0 : Shape 116257:=primeShape curve116257a0 (by
  constructor
  · change Nat.Prime 116257;norm_num
  · decide +kernel) no116257a0
theorem viaConic116257 : PowerfulEuclid.Cube.Primitive.SquareGoal 116257:=squareGoal (by decide +kernel) (clearNorm 116257 116257 (by norm_num) (by decide) (by decide) [shape116257o0] (by decide +kernel))
private def curve116273a0 : Chart := ⟨116273,35539009,17576156,23515588574098235149,394640671072464000,138998952613840263422803,-1621171333869464761,-27206639591678651,-26088377,249995189625426911510760784957,4674553,-44794498471449881511730735860,210532,22,4⟩
private def box116273a0 := curve116273a0.asBox
private theorem pass116273a0 : window curve116273a0 box116273a0 qs29 0 5=true := by decide +kernel
private theorem no116273a0 {u v:ℤ} : ¬ Parameters curve116273a0 u v := by
  apply misses (b:=box116273a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass116273a0
private def shape116273o0 : Shape 116273:=primeShape curve116273a0 (by
  constructor
  · change Nat.Prime 116273;norm_num
  · decide +kernel) no116273a0
theorem viaConic116273 : PowerfulEuclid.Cube.Primitive.SquareGoal 116273:=squareGoal (by decide +kernel) (clearNorm 116273 116273 (by norm_num) (by decide) (by decide) [shape116273o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,3,11,19,3,5,7,3,0,13,3,0,0,3,79,5,3,0,0,3,5,293,3,307,11,3,43,7,3,23,5,3]
private def accepted : List ℕ:=[116113,116161,116177,116257,116273]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7249+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7249 {b : ℕ} (lo : 115985≤b) (hi : b<116497) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7249,by omega⟩
  have eq : 16*(7249+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic116113
  · exact viaConic116161
  · exact viaConic116177
  · exact viaConic116257
  · exact viaConic116273
#print axioms conicRange7249
end PrimeQuartic191889.AllSmall
