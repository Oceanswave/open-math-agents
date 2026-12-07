import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve55633a0 : Chart := ⟨55633,12579751,3733056,4958075740816,1517227733493,14970622282088599,2262910955603,692476565455,-18905,-129172731357942969757,-31273,-213679916834538507972,365956,19,17⟩
private def box55633a0 := curve55633a0.asBox
private theorem pass55633a0 : window curve55633a0 box55633a0 qs29 0 18=true := by decide +kernel
private theorem no55633a0 {u v:ℤ} : ¬ Parameters curve55633a0 u v := by
  apply misses (b:=box55633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55633a0
private def shape55633o0 : Shape 55633:=primeShape curve55633a0 (by
  constructor
  · change Nat.Prime 55633;norm_num
  · decide +kernel) no55633a0
theorem viaConic55633 : PowerfulEuclid.Cube.Primitive.SquareGoal 55633:=squareGoal (by decide +kernel) (clearNorm 55633 55633 (by norm_num) (by decide) (by decide) [shape55633o0] (by decide +kernel))
private def curve55681a0 : Chart := ⟨55681,12439585,4229496,24848932502119057462147,48910711930216991744,87582835217973926231582157,-12198111478479626678897,-24009816782500098261,-745095777,32034353491193896714093341328736503,3966446798,-170531846714715916070422521246537635,365719,27,9⟩
private def box55681a0 := curve55681a0.asBox
private theorem pass55681a0 : window curve55681a0 box55681a0 qs29 0 10=true := by decide +kernel
private theorem no55681a0 {u v:ℤ} : ¬ Parameters curve55681a0 u v := by
  apply misses (b:=box55681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55681a0
private def shape55681o0 : Shape 55681:=primeShape curve55681a0 (by
  constructor
  · change Nat.Prime 55681;norm_num
  · decide +kernel) no55681a0
theorem viaConic55681 : PowerfulEuclid.Cube.Primitive.SquareGoal 55681:=squareGoal (by decide +kernel) (clearNorm 55681 55681 (by norm_num) (by decide) (by decide) [shape55681o0] (by decide +kernel))
private def curve55697a0 : Chart := ⟨55697,13143548,167087,395547327,215468,1434008382026,-66720662,-36345,89,-21527995263249,-327,79097241023398,365640,17,12⟩
private def box55697a0 := curve55697a0.asBox
private theorem pass55697a0 : window curve55697a0 box55697a0 qs29 0 13=true := by decide +kernel
private theorem no55697a0 {u v:ℤ} : ¬ Parameters curve55697a0 u v := by
  apply misses (b:=box55697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55697a0
private def shape55697o0 : Shape 55697:=primeShape curve55697a0 (by
  constructor
  · change Nat.Prime 55697;norm_num
  · decide +kernel) no55697a0
theorem viaConic55697 : PowerfulEuclid.Cube.Primitive.SquareGoal 55697:=squareGoal (by decide +kernel) (clearNorm 55697 55697 (by norm_num) (by decide) (by decide) [shape55697o0] (by decide +kernel))
private def curve55793a0 : Chart := ⟨55793,12238369,4888564,211158581,1369328,736772543803,-31485625,-204179,81,-8898607184629,-277,30431039384472,365168,20,13⟩
private def box55793a0 := curve55793a0.asBox
private theorem pass55793a0 : window curve55793a0 box55793a0 qs29 0 14=true := by decide +kernel
private theorem no55793a0 {u v:ℤ} : ¬ Parameters curve55793a0 u v := by
  apply misses (b:=box55793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55793a0
private def shape55793o0 : Shape 55793:=primeShape curve55793a0 (by
  constructor
  · change Nat.Prime 55793;norm_num
  · decide +kernel) no55793a0
theorem viaConic55793 : PowerfulEuclid.Cube.Primitive.SquareGoal 55793:=squareGoal (by decide +kernel) (clearNorm 55793 55793 (by norm_num) (by decide) (by decide) [shape55793o0] (by decide +kernel))
private def curve55889a0 : Chart := ⟨55889,11530937,6450680,3311355435571,1071684235589,8210408879170960,1444633581995,467539974536,9501,34031885407124643535,31504,112845018194511606139,364698,31,13⟩
private def box55889a0 := curve55889a0.asBox
private theorem pass55889a0 : window curve55889a0 box55889a0 qs29 0 14=true := by decide +kernel
private theorem no55889a0 {u v:ℤ} : ¬ Parameters curve55889a0 u v := by
  apply misses (b:=box55889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55889a0
private def shape55889o0 : Shape 55889:=primeShape curve55889a0 (by
  constructor
  · change Nat.Prime 55889;norm_num
  · decide +kernel) no55889a0
theorem viaConic55889 : PowerfulEuclid.Cube.Primitive.SquareGoal 55889:=squareGoal (by decide +kernel) (clearNorm 55889 55889 (by norm_num) (by decide) (by decide) [shape55889o0] (by decide +kernel))
private def curve55921a0 : Chart := ⟨55921,12984956,2502945,3474417446973,2469527963500,5882844267786118,658292267531,467897478537,15209,16952149286624115546,19047,21230034023428859807,364541,28,27⟩
private def box55921a0 := curve55921a0.asBox
private theorem pass55921a0 : window curve55921a0 box55921a0 qs29 0 28=true := by decide +kernel
private theorem no55921a0 {u v:ℤ} : ¬ Parameters curve55921a0 u v := by
  apply misses (b:=box55921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55921a0
private def shape55921o0 : Shape 55921:=primeShape curve55921a0 (by
  constructor
  · change Nat.Prime 55921;norm_num
  · decide +kernel) no55921a0
theorem viaConic55921 : PowerfulEuclid.Cube.Primitive.SquareGoal 55921:=squareGoal (by decide +kernel) (clearNorm 55921 55921 (by norm_num) (by decide) (by decide) [shape55921o0] (by decide +kernel))
private def curve55969a0 : Chart := ⟨55969,12999735,2516228,2729631224971262920367100640168427496100076,966632229849162921682606067569738552401285,8451893433364464505662613733515728467572061895,-1207897222847246109588750365263787793219081,-427747299806675158651120558022909768763409,-6587723876741997262,24638564731140915634476611409462895545435606098900826061531862609,-27141098947211721541,101509677059490745401692676526108378874020508040887381937593137414,364307,19,17⟩
private def box55969a0 := curve55969a0.asBox
private theorem pass55969a0 : window curve55969a0 box55969a0 qs29 0 18=true := by decide +kernel
private theorem no55969a0 {u v:ℤ} : ¬ Parameters curve55969a0 u v := by
  apply misses (b:=box55969a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55969a0
private def curve55969a1 : Chart := ⟨55969,12999735,2516228,9485484238214577066959178725959841833203416348920942730632822928,3359052569630880728912665167994195265202952077509166871140882105,29370378390982838685980830493467811258827811213851874496123923432565,-258874983542628387124274031173487276785838111455728719288606217,-91674252662686955892310529753260626620021037898268335136129128,-598534242439094931323320883287,479765617545812408947600005794052688586013224776429603166880009970578473876160401106349365111921,-1908546196075997700016540578212,1529828670526375995186268698894262180483379694781367022209007623429862790166827858900615028821973,364307,38,8⟩
private def box55969a1 := curve55969a1.asBox
private theorem pass55969a1 : window curve55969a1 box55969a1 qs29 0 9=true := by decide +kernel
private theorem no55969a1 {u v:ℤ} : ¬ Parameters curve55969a1 u v := by
  apply misses (b:=box55969a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass55969a1
private def shape55969o0 : Shape 55969:=doubleShape curve55969a0 curve55969a1 97 577 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no55969a0 no55969a1
private def shape55969o1 : Shape 55969:=badShape 55969 97 5652460 11973897 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic55969 : PowerfulEuclid.Cube.Primitive.SquareGoal 55969:=squareGoal (by decide +kernel) (clearNorm 55969 97 (by norm_num) (by decide) (by decide) [shape55969o0,shape55969o1] (by decide +kernel))
private def shape56033o0 : Shape 56033:=badShape 56033 137 1031056 13223599 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape56033o1 : Shape 56033:=badShape 56033 137 7485361 10949704 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic56033 : PowerfulEuclid.Cube.Primitive.SquareGoal 56033:=squareGoal (by decide +kernel) (clearNorm 56033 137 (by norm_num) (by decide) (by decide) [shape56033o0,shape56033o1] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,7,3,0,11,3,0,0,3,23,5,3,17,0,3,5,19,3,59,0,3,0,7,3,0,5,3,13,0,3,5]
private def accepted : List ℕ:=[55633,55681,55697,55793,55889,55921,55969,56033]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3473+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3473 {b : ℕ} (lo : 55569≤b) (hi : b<56081) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3473,by omega⟩
  have eq : 16*(3473+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic55633
  · exact viaConic55681
  · exact viaConic55697
  · exact viaConic55793
  · exact viaConic55889
  · exact viaConic55921
  · exact viaConic55969
  · exact viaConic56033
#print axioms conicRange3473
end PrimeQuartic191889.AllSmall
