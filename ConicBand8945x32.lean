import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve143137a0 : Chart := ⟨143137,36760337,39765528,1512961466841255343603317813,37241186227959425885220437,8922680008617977799624664987708,-282270854487129741850480235,-6948029866634665500846638,210849808200,-350999662830592835596714421812244013295081,473090989921,-787550054553297874499750351446094770733473,180141,12,6⟩
private def box143137a0 := curve143137a0.asBox
private theorem pass143137a0 : window curve143137a0 box143137a0 qs29 0 7=true := by decide +kernel
private theorem no143137a0 {u v:ℤ} : ¬ Parameters curve143137a0 u v := by
  apply misses (b:=box143137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143137a0
private def shape143137o0 : Shape 143137:=primeShape curve143137a0 (by
  constructor
  · change Nat.Prime 143137;norm_num
  · decide +kernel) no143137a0
theorem viaConic143137 : PowerfulEuclid.Cube.Primitive.SquareGoal 143137:=squareGoal (by decide +kernel) (clearNorm 143137 143137 (by norm_num) (by decide) (by decide) [shape143137o0] (by decide +kernel))
private def curve143201a0 : Chart := ⟨143201,6464495,53803024,3996327858696884969578914081356377045697165356120556,69698971388340110736823800035654399059559679411215,8557926876117679406130076577792960248487465351894112655,609954751782658364177442288918375979676806255386761,10638070822984035514932681273938547165831224502886,-371088954757386295845759,-484711259028504461355930951005373337924354196398746103816431186751109748207857,235779678110204400437825,307972153751789657562957069095628677156852916192955769901730964139289461424336,180081,15,12⟩
private def box143201a0 := curve143201a0.asBox
private theorem pass143201a0 : window curve143201a0 box143201a0 qs29 0 13=true := by decide +kernel
private theorem no143201a0 {u v:ℤ} : ¬ Parameters curve143201a0 u v := by
  apply misses (b:=box143201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143201a0
private def curve143201a1 : Chart := ⟨143201,6464495,53803024,1990337085164596028646847601477667952502924648266625778055754927196297044484,34712979629572812827663156990204897248463751020407507230053154064710250535,4262202661024404154077925795413318094912892945372482679298300887326508292138265,-557604865297103264320875979214062601895877378774500465495994160167167778547,-9725049326912548267714679137501112323773314432192330173628690391933778241,134965436379582877043137156138879385,-161159747571868588194320535031042931631462706301982067738123398151337419718119344171488492584657515840062313307351,156583832068767627954600161064165571,-186973876623244268863152339299339257200994662529447119269293651528566159134296802896654375023531564396844578363492,180081,26,6⟩
private def box143201a1 := curve143201a1.asBox
private theorem pass143201a1 : window curve143201a1 box143201a1 qs29 0 7=true := by decide +kernel
private theorem no143201a1 {u v:ℤ} : ¬ Parameters curve143201a1 u v := by
  apply misses (b:=box143201a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143201a1
private def shape143201o0 : Shape 143201:=doubleShape curve143201a0 curve143201a1 89 1609 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no143201a0 no143201a1
private def shape143201o1 : Shape 143201:=badShape 143201 89 17538415 51273376 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic143201 : PowerfulEuclid.Cube.Primitive.SquareGoal 143201:=squareGoal (by decide +kernel) (clearNorm 143201 89 (by norm_num) (by decide) (by decide) [shape143201o0,shape143201o1] (by decide +kernel))
private def curve143249a0 : Chart := ⟨143249,52375520,14011207,25140037819180187554467171561,18295098781030515632280880,181905328810943917107230183377720,-12440497934205064594844281504,-9053293405065757683098279,-1245832299106,112144207061204959828952077935564375833197985,-980437734395,88254584806888656467482197162572594803420029,180036,10,6⟩
private def box143249a0 := curve143249a0.asBox
private theorem pass143249a0 : window curve143249a0 box143249a0 qs29 0 7=true := by decide +kernel
private theorem no143249a0 {u v:ℤ} : ¬ Parameters curve143249a0 u v := by
  apply misses (b:=box143249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143249a0
private def shape143249o0 : Shape 143249:=primeShape curve143249a0 (by
  constructor
  · change Nat.Prime 143249;norm_num
  · decide +kernel) no143249a0
theorem viaConic143249 : PowerfulEuclid.Cube.Primitive.SquareGoal 143249:=squareGoal (by decide +kernel) (clearNorm 143249 143249 (by norm_num) (by decide) (by decide) [shape143249o0] (by decide +kernel))
private def curve143281a0 : Chart := ⟨143281,30759479,44669160,120822130213681,303301625,670091937952402512,22828396983526,57306471,108385,13722476716891437159836,15969,2021813264677209577021,180005,10,9⟩
private def box143281a0 := curve143281a0.asBox
private theorem pass143281a0 : window curve143281a0 box143281a0 qs29 0 10=true := by decide +kernel
private theorem no143281a0 {u v:ℤ} : ¬ Parameters curve143281a0 u v := by
  apply misses (b:=box143281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143281a0
private def shape143281o0 : Shape 143281:=primeShape curve143281a0 (by
  constructor
  · change Nat.Prime 143281;norm_num
  · decide +kernel) no143281a0
theorem viaConic143281 : PowerfulEuclid.Cube.Primitive.SquareGoal 143281:=squareGoal (by decide +kernel) (clearNorm 143281 143281 (by norm_num) (by decide) (by decide) [shape143281o0] (by decide +kernel))
private def curve143329a0 : Chart := ⟨143329,49692375,21796892,26449455831958544,139298709139875,186015857493354164025,10209009136052101,53766769467179,-1866160,-133987935663316146757594121,-413959,-29721734395363038965376444,179960,8,8⟩
private def box143329a0 := curve143329a0.asBox
private theorem pass143329a0 : window curve143329a0 box143329a0 qs29 0 9=true := by decide +kernel
private theorem no143329a0 {u v:ℤ} : ¬ Parameters curve143329a0 u v := by
  apply misses (b:=box143329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143329a0
private def shape143329o0 : Shape 143329:=primeShape curve143329a0 (by
  constructor
  · change Nat.Prime 143329;norm_num
  · decide +kernel) no143329a0
theorem viaConic143329 : PowerfulEuclid.Cube.Primitive.SquareGoal 143329:=squareGoal (by decide +kernel) (clearNorm 143329 143329 (by norm_num) (by decide) (by decide) [shape143329o0] (by decide +kernel))
private def curve143489a0 : Chart := ⟨143489,53258137,10857220,591650387611405187,266161594144142543,3383878676165583496480,259088399244088693,116554273961454900,-93167,-138057406110266259172973639,-23386329,-34654501273855517668470911696,179810,29,3⟩
private def box143489a0 := curve143489a0.asBox
private theorem pass143489a0 : window curve143489a0 box143489a0 qs29 0 4=true := by decide +kernel
private theorem no143489a0 {u v:ℤ} : ¬ Parameters curve143489a0 u v := by
  apply misses (b:=box143489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143489a0
private def shape143489o0 : Shape 143489:=primeShape curve143489a0 (by
  constructor
  · change Nat.Prime 143489;norm_num
  · decide +kernel) no143489a0
theorem viaConic143489 : PowerfulEuclid.Cube.Primitive.SquareGoal 143489:=squareGoal (by decide +kernel) (clearNorm 143489 143489 (by norm_num) (by decide) (by decide) [shape143489o0] (by decide +kernel))
private def curve143537a0 : Chart := ⟨143537,53480383,9855092,41036217443455787,1416549390028183,298003955728339200724,-13042047342245533,-450204852160974,-1101126,104288758230549491888699689,-2664361,252344327686300273318464728,179765,10,5⟩
private def box143537a0 := curve143537a0.asBox
private theorem pass143537a0 : window curve143537a0 box143537a0 qs29 0 6=true := by decide +kernel
private theorem no143537a0 {u v:ℤ} : ¬ Parameters curve143537a0 u v := by
  apply misses (b:=box143537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143537a0
private def shape143537o0 : Shape 143537:=primeShape curve143537a0 (by
  constructor
  · change Nat.Prime 143537;norm_num
  · decide +kernel) no143537a0
theorem viaConic143537 : PowerfulEuclid.Cube.Primitive.SquareGoal 143537:=squareGoal (by decide +kernel) (clearNorm 143537 143537 (by norm_num) (by decide) (by decide) [shape143537o0] (by decide +kernel))
private def curve143569a0 : Chart := ⟨143569,52848505,12895272,694966921,10071,5052181579036,53687247,778,147,57372435554261,-31,-12098948994436,179735,16,3⟩
private def box143569a0 := curve143569a0.asBox
private theorem pass143569a0 : window curve143569a0 box143569a0 qs29 0 4=true := by decide +kernel
private theorem no143569a0 {u v:ℤ} : ¬ Parameters curve143569a0 u v := by
  apply misses (b:=box143569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143569a0
private def shape143569o0 : Shape 143569:=primeShape curve143569a0 (by
  constructor
  · change Nat.Prime 143569;norm_num
  · decide +kernel) no143569a0
theorem viaConic143569 : PowerfulEuclid.Cube.Primitive.SquareGoal 143569:=squareGoal (by decide +kernel) (clearNorm 143569 143569 (by norm_num) (by decide) (by decide) [shape143569o0] (by decide +kernel))
private def curve143617a0 : Chart := ⟨143617,52426593,14617592,1049223784024012707,53009106231283853,7479409115001773882484,460428547247397547,23261868578071056,-3143707,-10318188731830247791445129458,18968508,62257915736177674914999797909,179690,13,4⟩
private def box143617a0 := curve143617a0.asBox
private theorem pass143617a0 : window curve143617a0 box143617a0 qs29 0 5=true := by decide +kernel
private theorem no143617a0 {u v:ℤ} : ¬ Parameters curve143617a0 u v := by
  apply misses (b:=box143617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass143617a0
private def shape143617o0 : Shape 143617:=primeShape curve143617a0 (by
  constructor
  · change Nat.Prime 143617;norm_num
  · decide +kernel) no143617a0
theorem viaConic143617 : PowerfulEuclid.Cube.Primitive.SquareGoal 143617:=squareGoal (by decide +kernel) (clearNorm 143617 143617 (by norm_num) (by decide) (by decide) [shape143617o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,37,3,5,0,3,43,0,3,0,7,3,0,5,3,13,19,3,5,191,3,11,0,3,7,0,3,0,5,3,0]
private def accepted : List ℕ:=[143137,143201,143249,143281,143329,143489,143537,143569,143617]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8945+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8945 {b : ℕ} (lo : 143121≤b) (hi : b<143633) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8945,by omega⟩
  have eq : 16*(8945+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic143137
  · exact viaConic143201
  · exact viaConic143249
  · exact viaConic143281
  · exact viaConic143329
  · exact viaConic143489
  · exact viaConic143537
  · exact viaConic143569
  · exact viaConic143617
#print axioms conicRange8945
end PrimeQuartic191889.AllSmall
