import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve130337a0 : Chart := ⟨130337,47028553,1563788,26408572687349,62473464729,181088285447631172,6757807643697,15986613986,20133,932952959505718192597,-16198,-750607064921950195385,193253,23,2⟩
private def box130337a0 := curve130337a0.asBox
private theorem pass130337a0 : window curve130337a0 box130337a0 qs29 0 3=true := by decide +kernel
private theorem no130337a0 {u v:ℤ} : ¬ Parameters curve130337a0 u v := by
  apply misses (b:=box130337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130337a0
private def shape130337o0 : Shape 130337:=primeShape curve130337a0 (by
  constructor
  · change Nat.Prime 130337;norm_num
  · decide +kernel) no130337a0
theorem viaConic130337 : PowerfulEuclid.Cube.Primitive.SquareGoal 130337:=squareGoal (by decide +kernel) (clearNorm 130337 130337 (by norm_num) (by decide) (by decide) [shape130337o0] (by decide +kernel))
private def curve130369a0 : Chart := ⟨130369,47071260,240697,4624727053347364167162071,739056912808099914455634,31295509160514668361376424172,1053553146284231401545280,168363608660647384718951,21580258007,153854072523679496121354068572915312481,4844331582,34537128439521859601023722783332861849,193218,9,7⟩
private def box130369a0 := curve130369a0.asBox
private theorem pass130369a0 : window curve130369a0 box130369a0 qs29 0 8=true := by decide +kernel
private theorem no130369a0 {u v:ℤ} : ¬ Parameters curve130369a0 u v := by
  apply misses (b:=box130369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130369a0
private def shape130369o0 : Shape 130369:=primeShape curve130369a0 (by
  constructor
  · change Nat.Prime 130369;norm_num
  · decide +kernel) no130369a0
theorem viaConic130369 : PowerfulEuclid.Cube.Primitive.SquareGoal 130369:=squareGoal (by decide +kernel) (clearNorm 130369 130369 (by norm_num) (by decide) (by decide) [shape130369o0] (by decide +kernel))
private def curve130513a0 : Chart := ⟨130513,34328591,32321196,24991075384425,5368940370907,108522268728366296,8040530832557,1727381872384,-17108,-597334890945076632395,52749,1841759303393841903332,193058,12,10⟩
private def box130513a0 := curve130513a0.asBox
private theorem pass130513a0 : window curve130513a0 box130513a0 qs29 0 11=true := by decide +kernel
private theorem no130513a0 {u v:ℤ} : ¬ Parameters curve130513a0 u v := by
  apply misses (b:=box130513a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130513a0
private def shape130513o0 : Shape 130513:=primeShape curve130513a0 (by
  constructor
  · change Nat.Prime 130513;norm_num
  · decide +kernel) no130513a0
theorem viaConic130513 : PowerfulEuclid.Cube.Primitive.SquareGoal 130513:=squareGoal (by decide +kernel) (clearNorm 130513 130513 (by norm_num) (by decide) (by decide) [shape130513o0] (by decide +kernel))
private def shape130561o0 : Shape 130561:=badShape 130561 137 12023009 45618120 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve130561a0 : Chart := ⟨130561,33161984,33553665,511844087945325359700304445558047528206,169500708416143728800210972041417814809,1383137026985852876991762271426748839152430,-90409211119516896784608427265816581873,-29939635316721195864942964024284715676,-152668524047109761,37298357137551244214819606963117477874971063991032045024344,-48225157043070076,11781859696579511241970863113836181765270532020820718246945,193004,14,14⟩
private def box130561a0 := curve130561a0.asBox
private theorem pass130561a0 : window curve130561a0 box130561a0 qs29 0 15=true := by decide +kernel
private theorem no130561a0 {u v:ℤ} : ¬ Parameters curve130561a0 u v := by
  apply misses (b:=box130561a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130561a0
private def curve130561a1 : Chart := ⟨130561,33161984,33553665,152448029067396325472006716397273860385791370770568434471006175,50484218792674125093566139239997501716068915986876468163407488,411954574957706657175308873322122558735067774784553260773175469952,-43687114587690385244663917084732934738172857945247869090033152,-14467290031611656134872203263644077497163824169428632092439521,47944253398950528509271662671,-5660013122917710246128256459800249947237341283121064888341943107598984148347785490174469857581,103897159805176829640965037381,-12265480140818118968204424908202412624955508060797606967065720147168223184756101837152647048160,193004,18,10⟩
private def box130561a1 := curve130561a1.asBox
private theorem pass130561a1 : window curve130561a1 box130561a1 qs29 0 11=true := by decide +kernel
private theorem no130561a1 {u v:ℤ} : ¬ Parameters curve130561a1 u v := by
  apply misses (b:=box130561a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130561a1
private def shape130561o1 : Shape 130561:=doubleShape curve130561a0 curve130561a1 137 953 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no130561a0 no130561a1
theorem viaConic130561 : PowerfulEuclid.Cube.Primitive.SquareGoal 130561:=squareGoal (by decide +kernel) (clearNorm 130561 137 (by norm_num) (by decide) (by decide) [shape130561o0,shape130561o1] (by decide +kernel))
private def shape130577o0 : Shape 130577:=badShape 130577 17 1507417 47160488 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve130577a0 : Chart := ⟨130577,46768633,6251312,172936009915414377822185174574064963757522297,22288128824683966938670122963398499855475776,1152076360892144084162520242785130506218333423731,51390641095854132731559673794699769115098024,6623266199374716893397880214965739315623625,36535795549384180979,12508304208532979491543859831218097477966413369437609671413368000672,-156710987100880867049,-53651184270171038654523192170777921950686391665997307249857413499813,192987,34,2⟩
private def box130577a0 := curve130577a0.asBox
private theorem pass130577a0 : window curve130577a0 box130577a0 qs29 0 3=true := by decide +kernel
private theorem no130577a0 {u v:ℤ} : ¬ Parameters curve130577a0 u v := by
  apply misses (b:=box130577a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130577a0
private def curve130577a1 : Chart := ⟨130577,46768633,6251312,9934060003152285149528908535102611819690162197798618925792057,1280309457376118541086041550185523992116359544763778707324608,66179367172133215566568253596158095378541634340104717952486455219,4906371975623799695402470107301951858004273526194448283914582,632337074650545187353116290995610756172855800160475682667401,3942004960195033715338295982,128846750033826672308930005777476122210199126280741734133533550841505684123864462258900882989,102257543046669318797197088453,3342347922199367785237125758947206039819558089121600281622995096232364029217997546792211267888,192987,24,2⟩
private def box130577a1 := curve130577a1.asBox
private theorem pass130577a1 : window curve130577a1 box130577a1 qs29 0 3=true := by decide +kernel
private theorem no130577a1 {u v:ℤ} : ¬ Parameters curve130577a1 u v := by
  apply misses (b:=box130577a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130577a1
private def shape130577o1 : Shape 130577:=doubleShape curve130577a0 curve130577a1 17 7681 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no130577a0 no130577a1
theorem viaConic130577 : PowerfulEuclid.Cube.Primitive.SquareGoal 130577:=squareGoal (by decide +kernel) (clearNorm 130577 17 (by norm_num) (by decide) (by decide) [shape130577o0,shape130577o1] (by decide +kernel))
private def curve130657a0 : Chart := ⟨130657,38038257,27992312,3475437347620301,44457008284611,21230311527310679364,1696067941787339,21695717401130,-657561,-6812808722414854719423311,294886,3055232766112994610069427,192898,9,9⟩
private def box130657a0 := curve130657a0.asBox
private theorem pass130657a0 : window curve130657a0 box130657a0 qs29 0 10=true := by decide +kernel
private theorem no130657a0 {u v:ℤ} : ¬ Parameters curve130657a0 u v := by
  apply misses (b:=box130657a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130657a0
private def shape130657o0 : Shape 130657:=primeShape curve130657a0 (by
  constructor
  · change Nat.Prime 130657;norm_num
  · decide +kernel) no130657a0
theorem viaConic130657 : PowerfulEuclid.Cube.Primitive.SquareGoal 130657:=squareGoal (by decide +kernel) (clearNorm 130657 130657 (by norm_num) (by decide) (by decide) [shape130657o0] (by decide +kernel))
private def curve130769a0 : Chart := ⟨130769,43715540,18032497,45832331530149022,7134443668310593,278946261931656717776,-11745208106344433,-1828305975491944,1793859,-128232354127101852532115878,-1281155,91582182128978461451420049,192774,12,7⟩
private def box130769a0 := curve130769a0.asBox
private theorem pass130769a0 : window curve130769a0 box130769a0 qs29 0 8=true := by decide +kernel
private theorem no130769a0 {u v:ℤ} : ¬ Parameters curve130769a0 u v := by
  apply misses (b:=box130769a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130769a0
private def shape130769o0 : Shape 130769:=primeShape curve130769a0 (by
  constructor
  · change Nat.Prime 130769;norm_num
  · decide +kernel) no130769a0
theorem viaConic130769 : PowerfulEuclid.Cube.Primitive.SquareGoal 130769:=squareGoal (by decide +kernel) (clearNorm 130769 130769 (by norm_num) (by decide) (by decide) [shape130769o0] (by decide +kernel))
private def curve130817a0 : Chart := ⟨130817,44183207,16927108,4519357914283100603,214713493652331617,29453967536919145291132,-449181056590428167,-21340472645056146,-932059,2728549918589037322345383960,-42771301,125210560556249347535154366101,192721,15,5⟩
private def box130817a0 := curve130817a0.asBox
private theorem pass130817a0 : window curve130817a0 box130817a0 qs29 0 6=true := by decide +kernel
private theorem no130817a0 {u v:ℤ} : ¬ Parameters curve130817a0 u v := by
  apply misses (b:=box130817a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass130817a0
private def shape130817o0 : Shape 130817:=primeShape curve130817a0 (by
  constructor
  · change Nat.Prime 130817;norm_num
  · decide +kernel) no130817a0
theorem viaConic130817 : PowerfulEuclid.Cube.Primitive.SquareGoal 130817:=squareGoal (by decide +kernel) (clearNorm 130817 130817 (by norm_num) (by decide) (by decide) [shape130817o0] (by decide +kernel))
private def ws : Array ℕ:=#[19,0,3,0,5,3,7,23,3,5,13,3,0,7,3,0,0,3,211,5,3,0,149,3,5,37,3,7,0,3,11,0]
private def accepted : List ℕ:=[130337,130369,130513,130561,130577,130657,130769,130817]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8145+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8145 {b : ℕ} (lo : 130321≤b) (hi : b<130833) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8145,by omega⟩
  have eq : 16*(8145+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic130337
  · exact viaConic130369
  · exact viaConic130513
  · exact viaConic130561
  · exact viaConic130577
  · exact viaConic130657
  · exact viaConic130769
  · exact viaConic130817
#print axioms conicRange8145
end PrimeQuartic191889.AllSmall
