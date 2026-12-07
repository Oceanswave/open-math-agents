import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve66977a0 : Chart := ⟨66977,14650103,9264332,171444532,14650103,617196443149,-10784031,-921506,13,-504689484574,-292,11336102268893,318408,24,10⟩
private def box66977a0 := curve66977a0.asBox
private theorem pass66977a0 : window curve66977a0 box66977a0 qs29 0 11=true := by decide +kernel
private theorem no66977a0 {u v:ℤ} : ¬ Parameters curve66977a0 u v := by
  apply misses (b:=box66977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66977a0
private def shape66977o0 : Shape 66977:=primeShape curve66977a0 (by
  constructor
  · change Nat.Prime 66977;norm_num
  · decide +kernel) no66977a0
theorem viaConic66977 : PowerfulEuclid.Cube.Primitive.SquareGoal 66977:=squareGoal (by decide +kernel) (clearNorm 66977 66977 (by norm_num) (by decide) (by decide) [shape66977o0] (by decide +kernel))
private def curve67009a0 : Chart := ⟨67009,331425,17342848,41437539867779382713601340691874948330461,111139937823296376732519982916967948075,20232039531868755879122404616220017449552140,-7457629448328918396611665293437620789589,-20002164120774508738046778666546625534,-573224333097047089,2087233898859823652966222413061173235678499796820935865190715,926584500371246421,-3373894769755930298786405404332017251384195599124093011761944,318294,50,26⟩
private def box67009a0 := curve67009a0.asBox
private theorem pass67009a0 : window curve67009a0 box67009a0 qs29 0 27=true := by decide +kernel
private theorem no67009a0 {u v:ℤ} : ¬ Parameters curve67009a0 u v := by
  apply misses (b:=box67009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67009a0
private def curve67009a1 : Chart := ⟨67009,331425,17342848,2886545510712467532480769175711630862243073127673723679488341,7742025458276570840432120255055191398360309815472865795700,1409367039395203742676521434611084902026076333830478025688012515,-843101521712998027770536274809836158087454150108090430655829,-2261288942367187151654729352027387239994810386859801490039,1550770258549804621860879369,-638370835630278200950682635546139282474933013484125862259107764508098344858501269150010870,-11097335922683387785035465518,4568191559759515189615223485607988626212209409335527023573815148780038032762526361006040411,318294,44,30⟩
private def box67009a1 := curve67009a1.asBox
private theorem pass67009a1 : window curve67009a1 box67009a1 qs29 0 31=true := by decide +kernel
private theorem no67009a1 {u v:ℤ} : ¬ Parameters curve67009a1 u v := by
  apply misses (b:=box67009a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67009a1
private def shape67009o0 : Shape 67009:=doubleShape curve67009a0 curve67009a1 113 593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no67009a0 no67009a1
private def curve67009a2 : Chart := ⟨67009,15848927,7049520,370825055555511452557052611484709596421908,212453878844179368498002620445840090186951,594365245678169510750351789531794844402150241,127095358292649064213223327054141749953441,72815742754798628320697792703000158633474,3039671752685043887,619213924548281915515846682036658864862885282429031421469443919,5640241135726280481,1148977959862499196831158584379042661695088680233725613551987920,318294,44,14⟩
private def box67009a2 := curve67009a2.asBox
private theorem pass67009a2 : window curve67009a2 box67009a2 qs29 0 15=true := by decide +kernel
private theorem no67009a2 {u v:ℤ} : ¬ Parameters curve67009a2 u v := by
  apply misses (b:=box67009a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67009a2
private def curve67009a3 : Chart := ⟨67009,15848927,7049520,56500676257937733934404473081703030578343990897835000494360516308,32370487507474170259785867729690847596074300750918279468968306087,90560327092042489499241805239668077500168236858840092985516717704575,-16330757501267708031848361444120821235672921066517655312146729215,-9356252291017649505125819931149762061642546383291203374516239038,-433911893162071459752024538511,11357747786947029251470028898082928558699407826406898385498723474608890623307363525416915328542497,4690511606869905040828691354928,-122775265352493234349875396070332384346204367492443542149836747470615392754701352157336953632852065,318294,119,5⟩
private def box67009a3 := curve67009a3.asBox
private theorem pass67009a3 : window curve67009a3 box67009a3 qs29 0 6=true := by decide +kernel
private theorem no67009a3 {u v:ℤ} : ¬ Parameters curve67009a3 u v := by
  apply misses (b:=box67009a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67009a3
private def shape67009o1 : Shape 67009:=doubleShape curve67009a2 curve67009a3 113 593 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no67009a2 no67009a3
theorem viaConic67009 : PowerfulEuclid.Cube.Primitive.SquareGoal 67009:=squareGoal (by decide +kernel) (clearNorm 67009 113 (by norm_num) (by decide) (by decide) [shape67009o0,shape67009o1] (by decide +kernel))
private def curve67057a0 : Chart := ⟨67057,15609088,7608393,6666304702727,1829872512,26333937041132896,-2935277036754,-805721161,-14391,166867093967478365104,54572,-632775418802948324679,318123,33,6⟩
private def box67057a0 := curve67057a0.asBox
private theorem pass67057a0 : window curve67057a0 box67057a0 qs29 0 7=true := by decide +kernel
private theorem no67057a0 {u v:ℤ} : ¬ Parameters curve67057a0 u v := by
  apply misses (b:=box67057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67057a0
private def shape67057o0 : Shape 67057:=primeShape curve67057a0 (by
  constructor
  · change Nat.Prime 67057;norm_num
  · decide +kernel) no67057a0
theorem viaConic67057 : PowerfulEuclid.Cube.Primitive.SquareGoal 67057:=squareGoal (by decide +kernel) (clearNorm 67057 67057 (by norm_num) (by decide) (by decide) [shape67057o0] (by decide +kernel))
private def curve67073a0 : Chart := ⟨67073,6307936,16185089,21777920048,16581375,54589588373888,-10552829679,-8034763,-1284,33964667937950935,257,-6798224034309494,318066,25,13⟩
private def box67073a0 := curve67073a0.asBox
private theorem pass67073a0 : window curve67073a0 box67073a0 qs29 0 14=true := by decide +kernel
private theorem no67073a0 {u v:ℤ} : ¬ Parameters curve67073a0 u v := by
  apply misses (b:=box67073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67073a0
private def shape67073o0 : Shape 67073:=primeShape curve67073a0 (by
  constructor
  · change Nat.Prime 67073;norm_num
  · decide +kernel) no67073a0
theorem viaConic67073 : PowerfulEuclid.Cube.Primitive.SquareGoal 67073:=squareGoal (by decide +kernel) (clearNorm 67073 67073 (by norm_num) (by decide) (by decide) [shape67073o0] (by decide +kernel))
private def curve67121a0 : Chart := ⟨67121,16136300,6481919,2151,100,8468150,-1054,-49,0,1,1,-4149434,317895,21,10⟩
private def box67121a0 := curve67121a0.asBox
private theorem pass67121a0 : window curve67121a0 box67121a0 qs29 0 11=true := by decide +kernel
private theorem no67121a0 {u v:ℤ} : ¬ Parameters curve67121a0 u v := by
  apply misses (b:=box67121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67121a0
private def shape67121o0 : Shape 67121:=primeShape curve67121a0 (by
  constructor
  · change Nat.Prime 67121;norm_num
  · decide +kernel) no67121a0
theorem viaConic67121 : PowerfulEuclid.Cube.Primitive.SquareGoal 67121:=squareGoal (by decide +kernel) (clearNorm 67121 67121 (by norm_num) (by decide) (by decide) [shape67121o0] (by decide +kernel))
private def curve67153a0 : Chart := ⟨67153,17392716,567089,16578476289526618,1676317103514261,68555979757893180648,-6227350231723773,-629672686482464,-1336654,34420963538360609788290693,494027,-12721979924472359318028365,317782,19,8⟩
private def box67153a0 := curve67153a0.asBox
private theorem pass67153a0 : window curve67153a0 box67153a0 qs29 0 9=true := by decide +kernel
private theorem no67153a0 {u v:ℤ} : ¬ Parameters curve67153a0 u v := by
  apply misses (b:=box67153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67153a0
private def shape67153o0 : Shape 67153:=primeShape curve67153a0 (by
  constructor
  · change Nat.Prime 67153;norm_num
  · decide +kernel) no67153a0
theorem viaConic67153 : PowerfulEuclid.Cube.Primitive.SquareGoal 67153:=squareGoal (by decide +kernel) (clearNorm 67153 67153 (by norm_num) (by decide) (by decide) [shape67153o0] (by decide +kernel))
private def curve67169a0 : Chart := ⟨67169,17321047,1739540,4180421329799,467668269,17398116832946920,-73525978730,-8225431,-543,166158602861857783,-645239,197443850371974685166,317725,285,0⟩
private def box67169a0 := curve67169a0.asBox
private theorem pass67169a0 : window curve67169a0 box67169a0 qs29 0 1=true := by decide +kernel
private theorem no67169a0 {u v:ℤ} : ¬ Parameters curve67169a0 u v := by
  apply misses (b:=box67169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67169a0
private def shape67169o0 : Shape 67169:=primeShape curve67169a0 (by
  constructor
  · change Nat.Prime 67169;norm_num
  · decide +kernel) no67169a0
theorem viaConic67169 : PowerfulEuclid.Cube.Primitive.SquareGoal 67169:=squareGoal (by decide +kernel) (clearNorm 67169 67169 (by norm_num) (by decide) (by decide) [shape67169o0] (by decide +kernel))
private def curve67217a0 : Chart := ⟨67217,15486208,7992007,4710463992064,112569427431,18301460242571248,-1084990940631,-25928827640,-5904,24888258862920043387,82733,-348760216887866522618,317555,46,4⟩
private def box67217a0 := curve67217a0.asBox
private theorem pass67217a0 : window curve67217a0 box67217a0 qs29 0 5=true := by decide +kernel
private theorem no67217a0 {u v:ℤ} : ¬ Parameters curve67217a0 u v := by
  apply misses (b:=box67217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass67217a0
private def shape67217o0 : Shape 67217:=primeShape curve67217a0 (by
  constructor
  · change Nat.Prime 67217;norm_num
  · decide +kernel) no67217a0
theorem viaConic67217 : PowerfulEuclid.Cube.Primitive.SquareGoal 67217:=squareGoal (by decide +kernel) (clearNorm 67217 67217 (by norm_num) (by decide) (by decide) [shape67217o0] (by decide +kernel))
private def ws : Array ℕ:=#[13,3,5,47,3,7,31,3,29,0,3,0,5,3,0,0,3,5,0,3,0,0,3,59,0,3,7,5,3,173,83,3]
private def accepted : List ℕ:=[66977,67009,67057,67073,67121,67153,67169,67217]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4177+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4177 {b : ℕ} (lo : 66833≤b) (hi : b<67345) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4177,by omega⟩
  have eq : 16*(4177+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic66977
  · exact viaConic67009
  · exact viaConic67057
  · exact viaConic67073
  · exact viaConic67121
  · exact viaConic67153
  · exact viaConic67169
  · exact viaConic67217
#print axioms conicRange4177
end PrimeQuartic191889.AllSmall
