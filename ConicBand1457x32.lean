import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape23329o0 : Shape 23329:=badShape 23329 41 1036305 3409208 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape23329o1 : Shape 23329:=badShape 23329 41 2046385 2917008 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic23329 : PowerfulEuclid.Cube.Primitive.SquareGoal 23329:=squareGoal (by decide +kernel) (clearNorm 23329 41 (by norm_num) (by decide) (by decide) [shape23329o0,shape23329o1] (by decide +kernel))
private def curve23377a0 : Chart := ⟨23377,3193632,1604953,654745175824604198910596128416427219,130837130973440408331716530668435162,1019527252632678135459886415483930460774,281231588030753188992818627243684538,56198251588042594805937205624886503,2495388345596981,1092770024952834212875370144593984275175868717785932422,57117780499094176,25012779486358263005463042454766495920458107936761011933,701191,167,7⟩
private def box23377a0 := curve23377a0.asBox
private theorem pass23377a0 : window curve23377a0 box23377a0 qs29 0 8=true := by decide +kernel
private theorem no23377a0 {u v:ℤ} : ¬ Parameters curve23377a0 u v := by
  apply misses (b:=box23377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23377a0
private def curve23377a1 : Chart := ⟨23377,3193632,1604953,43789355273703626465411316919001367536015638031532001224,8750386902770928427925411318424266590104617401875010109,68185979408750744300783610095858626818342286132846239120612,-17698990262519739591423976345937739447186195848236124837,-3536773072300227068939749794087205940049558407538549818,-56053257713432251277259775,1544812875258771946641162457710567803515839971282316265779224123315344546004182219643,147823875021299656391926107,-4073986681934178957000663864670185564942883873196953323926729998244868884587935703112,701191,40,31⟩
private def box23377a1 := curve23377a1.asBox
private theorem pass23377a1 : window curve23377a1 box23377a1 qs29 0 32=true := by decide +kernel
private theorem no23377a1 {u v:ℤ} : ¬ Parameters curve23377a1 u v := by
  apply misses (b:=box23377a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23377a1
private def shape23377o0 : Shape 23377:=doubleShape curve23377a0 curve23377a1 97 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23377a0 no23377a1
private def curve23377a2 : Chart := ⟨23377,1627848,3182023,4614641355217575644670467162821697233,344338569082511293876663004919926622,4935525240541868518608194905456381438062,825695809960299542851727313592108645,61612353336557261778454172304244327,-19318092738124960,-17060028439731894823962113889071312434478678811918550499,27876949238772501,24618452415224394785854541487385467231685370542340927425,701191,49,35⟩
private def box23377a2 := curve23377a2.asBox
private theorem pass23377a2 : window curve23377a2 box23377a2 qs29 0 36=true := by decide +kernel
private theorem no23377a2 {u v:ℤ} : ¬ Parameters curve23377a2 u v := by
  apply misses (b:=box23377a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23377a2
private def curve23377a3 : Chart := ⟨23377,1627848,3182023,30357331639721836359102230460429125499953892189043088942353,2265224821028846848820440497978803703002177132637203305116,32468260263377095523165160599160016579842676800119885663962056,-1520575296943697689835942092299081398763182531981396268049,-113463361857970420554745465645187641313017644523789437611,-1168974150759418756585808499,1901114446320216657886717187231658976350964869339722456515466271544231348129883408455063,4277354794535399145499038760,-6956305224239167963605574303837909135627062254943197688035163429774722828976867037836621,701191,69,25⟩
private def box23377a3 := curve23377a3.asBox
private theorem pass23377a3 : window curve23377a3 box23377a3 qs29 0 26=true := by decide +kernel
private theorem no23377a3 {u v:ℤ} : ¬ Parameters curve23377a3 u v := by
  apply misses (b:=box23377a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23377a3
private def shape23377o1 : Shape 23377:=doubleShape curve23377a2 curve23377a3 97 241 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no23377a2 no23377a3
theorem viaConic23377 : PowerfulEuclid.Cube.Primitive.SquareGoal 23377:=squareGoal (by decide +kernel) (clearNorm 23377 97 (by norm_num) (by decide) (by decide) [shape23377o0,shape23377o1] (by decide +kernel))
private def curve23473a0 : Chart := ⟨23473,3552201,561304,9922247152493,365132126000,18578939253730457,1621947396685,59686590357,-1981,-6016336442048375655,-78404,-238114509037032228599,699039,32,26⟩
private def box23473a0 := curve23473a0.asBox
private theorem pass23473a0 : window curve23473a0 box23473a0 qs29 0 27=true := by decide +kernel
private theorem no23473a0 {u v:ℤ} : ¬ Parameters curve23473a0 u v := by
  apply misses (b:=box23473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23473a0
private def shape23473o0 : Shape 23473:=primeShape curve23473a0 (by
  constructor
  · change Nat.Prime 23473;norm_num
  · decide +kernel) no23473a0
theorem viaConic23473 : PowerfulEuclid.Cube.Primitive.SquareGoal 23473:=squareGoal (by decide +kernel) (clearNorm 23473 23473 (by norm_num) (by decide) (by decide) [shape23473o0] (by decide +kernel))
private def curve23537a0 : Chart := ⟨23537,458728,3581737,2390946022,15069223,1537586745986,762047115,4802893,477,233759924008897,466,228369233937413,697613,51,46⟩
private def box23537a0 := curve23537a0.asBox
private theorem pass23537a0 : window curve23537a0 box23537a0 qs29 0 47=true := by decide +kernel
private theorem no23537a0 {u v:ℤ} : ¬ Parameters curve23537a0 u v := by
  apply misses (b:=box23537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤46 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23537a0
private def shape23537o0 : Shape 23537:=primeShape curve23537a0 (by
  constructor
  · change Nat.Prime 23537;norm_num
  · decide +kernel) no23537a0
theorem viaConic23537 : PowerfulEuclid.Cube.Primitive.SquareGoal 23537:=squareGoal (by decide +kernel) (clearNorm 23537 23537 (by norm_num) (by decide) (by decide) [shape23537o0] (by decide +kernel))
private def curve23633a0 : Chart := ⟨23633,3270584,1582009,8631985850374,2871074224627,11761009410201722,-382957535565,-127375036121,8917,-4652680858802734839,-76255,39788065368173437832,695487,55,27⟩
private def box23633a0 := curve23633a0.asBox
private theorem pass23633a0 : window curve23633a0 box23633a0 qs29 0 28=true := by decide +kernel
private theorem no23633a0 {u v:ℤ} : ¬ Parameters curve23633a0 u v := by
  apply misses (b:=box23633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23633a0
private def shape23633o0 : Shape 23633:=primeShape curve23633a0 (by
  constructor
  · change Nat.Prime 23633;norm_num
  · decide +kernel) no23633a0
theorem viaConic23633 : PowerfulEuclid.Cube.Primitive.SquareGoal 23633:=squareGoal (by decide +kernel) (clearNorm 23633 23633 (by norm_num) (by decide) (by decide) [shape23633o0] (by decide +kernel))
private def curve23761a0 : Chart := ⟨23761,3255065,1679184,4068439789648643,741898691777861,6476886939962315916,-1130755075698428,-206198384333049,-122065,219734436508076032430233,2379938,-4284228364839695706958947,692675,63,19⟩
private def box23761a0 := curve23761a0.asBox
private theorem pass23761a0 : window curve23761a0 box23761a0 qs29 0 20=true := by decide +kernel
private theorem no23761a0 {u v:ℤ} : ¬ Parameters curve23761a0 u v := by
  apply misses (b:=box23761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass23761a0
private def shape23761o0 : Shape 23761:=primeShape curve23761a0 (by
  constructor
  · change Nat.Prime 23761;norm_num
  · decide +kernel) no23761a0
theorem viaConic23761 : PowerfulEuclid.Cube.Primitive.SquareGoal 23761:=squareGoal (by decide +kernel) (clearNorm 23761 23761 (by norm_num) (by decide) (by decide) [shape23761o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,5,3,0,149,3,5,11,3,0,83,3,43,0,3,7,5,3,11,0,3,5,7,3,23,61,3,0,13,3,29]
private def accepted : List ℕ:=[23329,23377,23473,23537,23633,23761]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1457+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1457 {b : ℕ} (lo : 23313≤b) (hi : b<23825) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1457,by omega⟩
  have eq : 16*(1457+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic23329
  · exact viaConic23377
  · exact viaConic23473
  · exact viaConic23537
  · exact viaConic23633
  · exact viaConic23761
#print axioms conicRange1457
end PrimeQuartic191889.AllSmall
