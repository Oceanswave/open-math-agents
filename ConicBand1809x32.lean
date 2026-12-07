import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve28961a0 : Chart := ⟨28961,4624009,1705660,22091593640981,9248018000,47497338039013057,4403135137120,1843247421,-27961,-264701826830979583630,-141802,-1342414378895124170019,597129,83,8⟩
private def box28961a0 := curve28961a0.asBox
private theorem pass28961a0 : window curve28961a0 box28961a0 qs29 0 9=true := by decide +kernel
private theorem no28961a0 {u v:ℤ} : ¬ Parameters curve28961a0 u v := by
  apply misses (b:=box28961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass28961a0
private def shape28961o0 : Shape 28961:=primeShape curve28961a0 (by
  constructor
  · change Nat.Prime 28961;norm_num
  · decide +kernel) no28961a0
theorem viaConic28961 : PowerfulEuclid.Cube.Primitive.SquareGoal 28961:=squareGoal (by decide +kernel) (clearNorm 28961 28961 (by norm_num) (by decide) (by decide) [shape28961o0] (by decide +kernel))
private def curve29009a0 : Chart := ⟨29009,4790927,1207780,59745447,33698267,82447337560,18139069,10230992,-100,-2503149645641,-61,-1526921283841,596387,39,36⟩
private def box29009a0 := curve29009a0.asBox
private theorem pass29009a0 : window curve29009a0 box29009a0 qs29 0 37=true := by decide +kernel
private theorem no29009a0 {u v:ℤ} : ¬ Parameters curve29009a0 u v := by
  apply misses (b:=box29009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤36 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29009a0
private def shape29009o0 : Shape 29009:=primeShape curve29009a0 (by
  constructor
  · change Nat.Prime 29009;norm_num
  · decide +kernel) no29009a0
theorem viaConic29009 : PowerfulEuclid.Cube.Primitive.SquareGoal 29009:=squareGoal (by decide +kernel) (clearNorm 29009 29009 (by norm_num) (by decide) (by decide) [shape29009o0] (by decide +kernel))
private def curve29041a0 : Chart := ⟨29041,4561336,1920105,4904567967602532598489872989865625,1970308164173526235585206761636244,7409752305067921554096439713624719852,-824817242681582399920803863113229,-331353170746459633920137871174011,-859133796396574,1070585773426516224249097081219304979462325300578573,-621078750414681,773940074480030094666170743279702435201297289470861,595894,50,24⟩
private def box29041a0 := curve29041a0.asBox
private theorem pass29041a0 : window curve29041a0 box29041a0 qs29 0 25=true := by decide +kernel
private theorem no29041a0 {u v:ℤ} : ¬ Parameters curve29041a0 u v := by
  apply misses (b:=box29041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤24 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29041a0
private def curve29041a1 : Chart := ⟨29041,4561336,1920105,2464690687047715943488142154670623971897100451435487761,990138217052049390534772770707799892011904252515659356,3723620025304395520810802090396815501744857821786818877400,-1221038342236276598350258526576139063605579251635747998,-490526755948508624512880659573061679209796569283201367,10155794502004945144202277,-18734673951975641062205665254580279834782626033804711722507773590066813677020746114,38439719912435070145492172,-70910810495679524986952607779720020760636037006986943815177903192574381450132641291,595894,64,18⟩
private def box29041a1 := curve29041a1.asBox
private theorem pass29041a1 : window curve29041a1 box29041a1 qs29 0 19=true := by decide +kernel
private theorem no29041a1 {u v:ℤ} : ¬ Parameters curve29041a1 u v := by
  apply misses (b:=box29041a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29041a1
private def shape29041o0 : Shape 29041:=doubleShape curve29041a0 curve29041a1 113 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no29041a0 no29041a1
private def curve29041a2 : Chart := ⟨29041,3455639,3542760,26356996824747858944993905786387138244979,9940687839229589406343464159924573670595,14236288194332072398560900914796230041928332,-8828044011431539267948157097158541485000,-3329545863367178971930627991439401322381,-669225510257617795,3191080969667917432773926660056624877583974095023649171037836,-2340517222515288046,11160333629651155570316337322562645252527843990595201981284749,595894,109,28⟩
private def box29041a2 := curve29041a2.asBox
private theorem pass29041a2 : window curve29041a2 box29041a2 qs29 0 29=true := by decide +kernel
private theorem no29041a2 {u v:ℤ} : ¬ Parameters curve29041a2 u v := by
  apply misses (b:=box29041a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29041a2
private def curve29041a3 : Chart := ⟨29041,3455639,3542760,3199067467834409492193544497105116927999626520599376681946180273,1206546075253804014413871665406506863305004882965683472547342135,1727922446097518869201154188694805943039751410834558646845341363784,1241746145975786483729452501480450983597120221612666550727008374,468331460324854151544378071365459655426652737058924417439787467,-331126197702450214514621131496,-222089082423701183063815523571677426171447312113030541340748868022627008943214977602366035862625,-398139544233704363233952429503,-267035488792434187927057292486325642460366520095304048313925204280131012502187312940341489872156,595894,78,40⟩
private def box29041a3 := curve29041a3.asBox
private theorem pass29041a3 : window curve29041a3 box29041a3 qs29 0 41=true := by decide +kernel
private theorem no29041a3 {u v:ℤ} : ¬ Parameters curve29041a3 u v := by
  apply misses (b:=box29041a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤40 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29041a3
private def shape29041o1 : Shape 29041:=doubleShape curve29041a2 curve29041a3 113 257 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no29041a2 no29041a3
theorem viaConic29041 : PowerfulEuclid.Cube.Primitive.SquareGoal 29041:=squareGoal (by decide +kernel) (clearNorm 29041 113 (by norm_num) (by decide) (by decide) [shape29041o0,shape29041o1] (by decide +kernel))
private def curve29137a0 : Chart := ⟨29137,4534777,2042568,145249456729,2503840896,306851604984301,23452491602,404279017,1404,69561666740987449,19273,954887466594765744,594421,80,9⟩
private def box29137a0 := curve29137a0.asBox
private theorem pass29137a0 : window curve29137a0 box29137a0 qs29 0 10=true := by decide +kernel
private theorem no29137a0 {u v:ℤ} : ¬ Parameters curve29137a0 u v := by
  apply misses (b:=box29137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29137a0
private def shape29137o0 : Shape 29137:=primeShape curve29137a0 (by
  constructor
  · change Nat.Prime 29137;norm_num
  · decide +kernel) no29137a0
theorem viaConic29137 : PowerfulEuclid.Cube.Primitive.SquareGoal 29137:=squareGoal (by decide +kernel) (clearNorm 29137 29137 (by norm_num) (by decide) (by decide) [shape29137o0] (by decide +kernel))
private def curve29153a0 : Chart := ⟨29153,4111279,2806144,268762826124713492,29577557268153171,498759647464687435699,-16111867437032351,-1773123495860935,7518285,-224795066067002684032140751,-4103356,122689440891962976335612303,594177,33,28⟩
private def box29153a0 := curve29153a0.asBox
private theorem pass29153a0 : window curve29153a0 box29153a0 qs29 0 29=true := by decide +kernel
private theorem no29153a0 {u v:ℤ} : ¬ Parameters curve29153a0 u v := by
  apply misses (b:=box29153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29153a0
private def shape29153o0 : Shape 29153:=primeShape curve29153a0 (by
  constructor
  · change Nat.Prime 29153;norm_num
  · decide +kernel) no29153a0
theorem viaConic29153 : PowerfulEuclid.Cube.Primitive.SquareGoal 29153:=squareGoal (by decide +kernel) (clearNorm 29153 29153 (by norm_num) (by decide) (by decide) [shape29153o0] (by decide +kernel))
private def curve29201a0 : Chart := ⟨29201,4960240,543751,21102803585424968,8385452361556911,40837622793325845968,-5266005238495687,-2092510404333817,-753569,7679352580562074025152429,-5318839,54202388899018140669092970,593444,76,11⟩
private def box29201a0 := curve29201a0.asBox
private theorem pass29201a0 : window curve29201a0 box29201a0 qs29 0 12=true := by decide +kernel
private theorem no29201a0 {u v:ℤ} : ¬ Parameters curve29201a0 u v := by
  apply misses (b:=box29201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29201a0
private def shape29201o0 : Shape 29201:=primeShape curve29201a0 (by
  constructor
  · change Nat.Prime 29201;norm_num
  · decide +kernel) no29201a0
theorem viaConic29201 : PowerfulEuclid.Cube.Primitive.SquareGoal 29201:=squareGoal (by decide +kernel) (clearNorm 29201 29201 (by norm_num) (by decide) (by decide) [shape29201o0] (by decide +kernel))
private def curve29297a0 : Chart := ⟨29297,3836063,3229652,1476,49,2807273,-241,-8,0,1,1,-458370,591985,40,22⟩
private def box29297a0 := curve29297a0.asBox
private theorem pass29297a0 : window curve29297a0 box29297a0 qs29 0 23=true := by decide +kernel
private theorem no29297a0 {u v:ℤ} : ¬ Parameters curve29297a0 u v := by
  apply misses (b:=box29297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass29297a0
private def shape29297o0 : Shape 29297:=primeShape curve29297a0 (by
  constructor
  · change Nat.Prime 29297;norm_num
  · decide +kernel) no29297a0
theorem viaConic29297 : PowerfulEuclid.Cube.Primitive.SquareGoal 29297:=squareGoal (by decide +kernel) (clearNorm 29297 29297 (by norm_num) (by decide) (by decide) [shape29297o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,0,3,79,0,3,0,7,3,19,5,3,0,0,3,5,0,3,23,11,3,7,0,3,139,5,3,29,7,3,5,59]
private def accepted : List ℕ:=[28961,29009,29041,29137,29153,29201,29297]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1809+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1809 {b : ℕ} (lo : 28945≤b) (hi : b<29457) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1809,by omega⟩
  have eq : 16*(1809+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic28961
  · exact viaConic29009
  · exact viaConic29041
  · exact viaConic29137
  · exact viaConic29153
  · exact viaConic29201
  · exact viaConic29297
#print axioms conicRange1809
end PrimeQuartic191889.AllSmall
