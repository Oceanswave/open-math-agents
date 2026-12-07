import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve121633a0 : Chart := ⟨121633,41591916,8344009,16457395790864543,385182734076,106136200889736503862,-1819860130680402,-42593537257,-203175,2384573445656855995776379,2152931,-25267981262121130236706462,203535,12,6⟩
private def box121633a0 := curve121633a0.asBox
private theorem pass121633a0 : window curve121633a0 box121633a0 qs29 0 7=true := by decide +kernel
private theorem no121633a0 {u v:ℤ} : ¬ Parameters curve121633a0 u v := by
  apply misses (b:=box121633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121633a0
private def shape121633o0 : Shape 121633:=primeShape curve121633a0 (by
  constructor
  · change Nat.Prime 121633;norm_num
  · decide +kernel) no121633a0
theorem viaConic121633 : PowerfulEuclid.Cube.Primitive.SquareGoal 121633:=squareGoal (by decide +kernel) (clearNorm 121633 121633 (by norm_num) (by decide) (by decide) [shape121633o0] (by decide +kernel))
private def curve121697a0 : Chart := ⟨121697,36106972,22330217,164128006219404571,28010812454187156,859651049597898653326,22312126371069680,3807886305513811,1784183,208506626607090457568270289,-5808604,-678816256704862707577017085,203455,20,5⟩
private def box121697a0 := curve121697a0.asBox
private theorem pass121697a0 : window curve121697a0 box121697a0 qs29 0 6=true := by decide +kernel
private theorem no121697a0 {u v:ℤ} : ¬ Parameters curve121697a0 u v := by
  apply misses (b:=box121697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121697a0
private def shape121697o0 : Shape 121697:=primeShape curve121697a0 (by
  constructor
  · change Nat.Prime 121697;norm_num
  · decide +kernel) no121697a0
theorem viaConic121697 : PowerfulEuclid.Cube.Primitive.SquareGoal 121697:=squareGoal (by decide +kernel) (clearNorm 121697 121697 (by norm_num) (by decide) (by decide) [shape121697o0] (by decide +kernel))
private def curve121729a0 : Chart := ⟨121729,41491692,9067175,12608646935250537318847682549450312581990408586,8813446621168674770958187968662727254232789039,36852822304120014327719727857819062782411794471340,2670743576055874792253615295897026805841988795,1866850270871660155214880207905532393852359471,542477169803526414917,4234634459371629032995640445022994103767997561699184384189497447874359,-682203107934126123916,-5325349986976528194648197439895174110328673165309590881647439340924279,203414,17,13⟩
private def box121729a0 := curve121729a0.asBox
private theorem pass121729a0 : window curve121729a0 box121729a0 qs29 0 14=true := by decide +kernel
private theorem no121729a0 {u v:ℤ} : ¬ Parameters curve121729a0 u v := by
  apply misses (b:=box121729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121729a0
private def curve121729a1 : Chart := ⟨121729,41491692,9067175,9054716096914969592241058559365032570660932219559590997872854081451,6329248284909902095159616846716550389240970026978833137784045244926,26465317416519068162760813619745685913805221904811322312804340005232100,2098803137330297940222849506729903225135577237528856041158711847371,1467063794726512338493101101500900956938301026212536648195857528897,-3529346488947324379575888333133,-21650516960536347183243190648009672394206337386736765672327825111156986406614120348747174016024175987,77941921912433869015470388031799,478128998551588451851098168989309517024952595535001314075921256991364852430765230172676484942169509764,203414,57,4⟩
private def box121729a1 := curve121729a1.asBox
private theorem pass121729a1 : window curve121729a1 box121729a1 qs29 0 5=true := by decide +kernel
private theorem no121729a1 {u v:ℤ} : ¬ Parameters curve121729a1 u v := by
  apply misses (b:=box121729a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121729a1
private def shape121729o0 : Shape 121729:=doubleShape curve121729a0 curve121729a1 41 2969 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no121729a0 no121729a1
private def shape121729o1 : Shape 121729:=badShape 121729 41 18427292 38264985 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic121729 : PowerfulEuclid.Cube.Primitive.SquareGoal 121729:=squareGoal (by decide +kernel) (clearNorm 121729 41 (by norm_num) (by decide) (by decide) [shape121729o0,shape121729o1] (by decide +kernel))
private def curve121889a0 : Chart := ⟨121889,24769420,34603063,1091787112507495,9782890884,5433634800219184130,-480661794162654,-4306940273,-170509,407886557473370769340932,-298176,713287757016813203520059,203214,19,5⟩
private def box121889a0 := curve121889a0.asBox
private theorem pass121889a0 : window curve121889a0 box121889a0 qs29 0 6=true := by decide +kernel
private theorem no121889a0 {u v:ℤ} : ¬ Parameters curve121889a0 u v := by
  apply misses (b:=box121889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121889a0
private def shape121889o0 : Shape 121889:=primeShape curve121889a0 (by
  constructor
  · change Nat.Prime 121889;norm_num
  · decide +kernel) no121889a0
theorem viaConic121889 : PowerfulEuclid.Cube.Primitive.SquareGoal 121889:=squareGoal (by decide +kernel) (clearNorm 121889 121889 (by norm_num) (by decide) (by decide) [shape121889o0] (by decide +kernel))
private def curve121921a0 : Chart := ⟨121921,28835856,31317985,25039307302109,599695692750,130874816678572806,4640709875398,111145795289,-16109,-390739013786629335831,-87943,-2133140548105875205226,203174,28,3⟩
private def box121921a0 := curve121921a0.asBox
private theorem pass121921a0 : window curve121921a0 box121921a0 qs29 0 4=true := by decide +kernel
private theorem no121921a0 {u v:ℤ} : ¬ Parameters curve121921a0 u v := by
  apply misses (b:=box121921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121921a0
private def shape121921o0 : Shape 121921:=primeShape curve121921a0 (by
  constructor
  · change Nat.Prime 121921;norm_num
  · decide +kernel) no121921a0
theorem viaConic121921 : PowerfulEuclid.Cube.Primitive.SquareGoal 121921:=squareGoal (by decide +kernel) (clearNorm 121921 121921 (by norm_num) (by decide) (by decide) [shape121921o0] (by decide +kernel))
private def curve121937a0 : Chart := ⟨121937,41580812,9169103,570132553,41580812,3606835465142,-22883437,-1668931,14,-2026748137469,463,-67027456260582,203154,14,5⟩
private def box121937a0 := curve121937a0.asBox
private theorem pass121937a0 : window curve121937a0 box121937a0 qs29 0 6=true := by decide +kernel
private theorem no121937a0 {u v:ℤ} : ¬ Parameters curve121937a0 u v := by
  apply misses (b:=box121937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121937a0
private def shape121937o0 : Shape 121937:=primeShape curve121937a0 (by
  constructor
  · change Nat.Prime 121937;norm_num
  · decide +kernel) no121937a0
theorem viaConic121937 : PowerfulEuclid.Cube.Primitive.SquareGoal 121937:=squareGoal (by decide +kernel) (clearNorm 121937 121937 (by norm_num) (by decide) (by decide) [shape121937o0] (by decide +kernel))
private def curve122033a0 : Chart := ⟨122033,29715649,30566356,1820542193543183,2656196222976,9909235119793981871,-857932821954372,-1251735845137,241637,-1128381877689725122494749,-490988,2292786126971956937238303,203034,12,8⟩
private def box122033a0 := curve122033a0.asBox
private theorem pass122033a0 : window curve122033a0 box122033a0 qs29 0 9=true := by decide +kernel
private theorem no122033a0 {u v:ℤ} : ¬ Parameters curve122033a0 u v := by
  apply misses (b:=box122033a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122033a0
private def shape122033o0 : Shape 122033:=primeShape curve122033a0 (by
  constructor
  · change Nat.Prime 122033;norm_num
  · decide +kernel) no122033a0
theorem viaConic122033 : PowerfulEuclid.Cube.Primitive.SquareGoal 122033:=squareGoal (by decide +kernel) (clearNorm 122033 122033 (by norm_num) (by decide) (by decide) [shape122033o0] (by decide +kernel))
private def curve122081a0 : Chart := ⟨122081,40027471,14740040,123078938766931648,40342495815125,778592773007683807597,-56084594136793853,-18383263025538,1558853,-553063973843175362579280308,5306301,-1882617487003595123869792519,202974,15,5⟩
private def box122081a0 := curve122081a0.asBox
private theorem pass122081a0 : window curve122081a0 box122081a0 qs29 0 6=true := by decide +kernel
private theorem no122081a0 {u v:ℤ} : ¬ Parameters curve122081a0 u v := by
  apply misses (b:=box122081a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122081a0
private def shape122081o0 : Shape 122081:=primeShape curve122081a0 (by
  constructor
  · change Nat.Prime 122081;norm_num
  · decide +kernel) no122081a0
theorem viaConic122081 : PowerfulEuclid.Cube.Primitive.SquareGoal 122081:=squareGoal (by decide +kernel) (clearNorm 122081 122081 (by norm_num) (by decide) (by decide) [shape122081o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,11,3,7,0,3,0,5,3,47,7,3,5,37,3,67,0,3,0,0,3,23,5,3,7,0,3,5,0,3,19]
private def accepted : List ℕ:=[121633,121697,121729,121889,121921,121937,122033,122081]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7601+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7601 {b : ℕ} (lo : 121617≤b) (hi : b<122129) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7601,by omega⟩
  have eq : 16*(7601+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic121633
  · exact viaConic121697
  · exact viaConic121729
  · exact viaConic121889
  · exact viaConic121921
  · exact viaConic121937
  · exact viaConic122033
  · exact viaConic122081
#print axioms conicRange7601
end PrimeQuartic191889.AllSmall
