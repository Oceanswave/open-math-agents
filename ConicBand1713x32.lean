import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve27409a0 : Chart := ⟨27409,4003335,2136448,69049584,17044615,113557758195,32673401,8065299,-103,-5534613670187,89,4782336083948,622312,43,25⟩
private def box27409a0 := curve27409a0.asBox
private theorem pass27409a0 : window curve27409a0 box27409a0 qs29 0 26=true := by decide +kernel
private theorem no27409a0 {u v:ℤ} : ¬ Parameters curve27409a0 u v := by
  apply misses (b:=box27409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27409a0
private def shape27409o0 : Shape 27409:=primeShape curve27409a0 (by
  constructor
  · change Nat.Prime 27409;norm_num
  · decide +kernel) no27409a0
theorem viaConic27409 : PowerfulEuclid.Cube.Primitive.SquareGoal 27409:=squareGoal (by decide +kernel) (clearNorm 27409 27409 (by norm_num) (by decide) (by decide) [shape27409o0] (by decide +kernel))
private def curve27457a0 : Chart := ⟨27457,4067128,2039103,16016746363409,41566126374,32259003496236938,6714008491065,17423971079,-34889,-471788181275898973958,53741,726715258389408889893,621496,67,12⟩
private def box27457a0 := curve27457a0.asBox
private theorem pass27457a0 : window curve27457a0 box27457a0 qs29 0 13=true := by decide +kernel
private theorem no27457a0 {u v:ℤ} : ¬ Parameters curve27457a0 u v := by
  apply misses (b:=box27457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27457a0
private def shape27457o0 : Shape 27457:=primeShape curve27457a0 (by
  constructor
  · change Nat.Prime 27457;norm_num
  · decide +kernel) no27457a0
theorem viaConic27457 : PowerfulEuclid.Cube.Primitive.SquareGoal 27457:=squareGoal (by decide +kernel) (clearNorm 27457 27457 (by norm_num) (by decide) (by decide) [shape27457o0] (by decide +kernel))
private def curve27617a0 : Chart := ⟨27617,3118633,3367132,13786386382961,7476437429,24332015305993268,-285464526208,-154809071,10912,-5497739271934949727,-132097,66553781580351086335,618793,59,16⟩
private def box27617a0 := curve27617a0.asBox
private theorem pass27617a0 : window curve27617a0 box27617a0 qs29 0 17=true := by decide +kernel
private theorem no27617a0 {u v:ℤ} : ¬ Parameters curve27617a0 u v := by
  apply misses (b:=box27617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27617a0
private def shape27617o0 : Shape 27617:=primeShape curve27617a0 (by
  constructor
  · change Nat.Prime 27617;norm_num
  · decide +kernel) no27617a0
theorem viaConic27617 : PowerfulEuclid.Cube.Primitive.SquareGoal 27617:=squareGoal (by decide +kernel) (clearNorm 27617 27617 (by norm_num) (by decide) (by decide) [shape27617o0] (by decide +kernel))
private def curve27697a0 : Chart := ⟨27697,3752577,2676788,12141349351677,533236441433,22747506681370092,-137460162530,-6037118757,-1703,438589617605886186,-77993,20086271312939448799,617452,34,27⟩
private def box27697a0 := curve27697a0.asBox
private theorem pass27697a0 : window curve27697a0 box27697a0 qs29 0 28=true := by decide +kernel
private theorem no27697a0 {u v:ℤ} : ¬ Parameters curve27697a0 u v := by
  apply misses (b:=box27697a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27697a0
private def shape27697o0 : Shape 27697:=primeShape curve27697a0 (by
  constructor
  · change Nat.Prime 27697;norm_num
  · decide +kernel) no27697a0
theorem viaConic27697 : PowerfulEuclid.Cube.Primitive.SquareGoal 27697:=squareGoal (by decide +kernel) (clearNorm 27697 27697 (by norm_num) (by decide) (by decide) [shape27697o0] (by decide +kernel))
private def curve27793a0 : Chart := ⟨27793,3966084,2395601,3529000347085,1713348288,7025952465387738,-675359406202,-327890555,-4424,5948446739457661735,154039,-207118622807260116636,615852,217,3⟩
private def box27793a0 := curve27793a0.asBox
private theorem pass27793a0 : window curve27793a0 box27793a0 qs29 0 4=true := by decide +kernel
private theorem no27793a0 {u v:ℤ} : ¬ Parameters curve27793a0 u v := by
  apply misses (b:=box27793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27793a0
private def shape27793o0 : Shape 27793:=primeShape curve27793a0 (by
  constructor
  · change Nat.Prime 27793;norm_num
  · decide +kernel) no27793a0
theorem viaConic27793 : PowerfulEuclid.Cube.Primitive.SquareGoal 27793:=squareGoal (by decide +kernel) (clearNorm 27793 27793 (by norm_num) (by decide) (by decide) [shape27793o0] (by decide +kernel))
private def curve27809a0 : Chart := ⟨27809,3505777,3035680,118654391996631949,18233502128141139,187233892541534501840,-6385292668911849,-981221558749490,-3379654,34052868122719290789224531,-6109909,61562492911645896078918157,615586,37,29⟩
private def box27809a0 := curve27809a0.asBox
private theorem pass27809a0 : window curve27809a0 box27809a0 qs29 0 30=true := by decide +kernel
private theorem no27809a0 {u v:ℤ} : ¬ Parameters curve27809a0 u v := by
  apply misses (b:=box27809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27809a0
private def shape27809o0 : Shape 27809:=primeShape curve27809a0 (by
  constructor
  · change Nat.Prime 27809;norm_num
  · decide +kernel) no27809a0
theorem viaConic27809 : PowerfulEuclid.Cube.Primitive.SquareGoal 27809:=squareGoal (by decide +kernel) (clearNorm 27809 27809 (by norm_num) (by decide) (by decide) [shape27809o0] (by decide +kernel))
private def shape27857o0 : Shape 27857:=badShape 27857 89 2471537 3938132 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve27857a0 : Chart := ⟨27857,3238193,3336388,5246380061729246705864568941151962361239051,1388502848720017271568314885022548183374424,5854743191422907379473276823049630187394971251,922359423511460331953313358886632553316181,244110924489006146276043540453874514449995,-22955213537975354907,-23628145017322590351494119752826279832215150344018534855999180568,37950370086815810759,39062884184846217570450659271831891127425444632511643926997438859,614791,43,39⟩
private def box27857a0 := curve27857a0.asBox
private theorem pass27857a0 : window curve27857a0 box27857a0 qs29 0 40=true := by decide +kernel
private theorem no27857a0 {u v:ℤ} : ¬ Parameters curve27857a0 u v := by
  apply misses (b:=box27857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27857a0
private def curve27857a1 : Chart := ⟨27857,3238193,3336388,36685062327905820838842184906189791389122017269702895591257232627,9709039937716443869904643168270117973407478927830169145127042432,40939012493204377001698800942630118364537381994809116937339474348251,8018119240093458194466248883995508669754887522907465785713061308,2122069174412221930762945519945516373928794324023709704272876091,1037776070357031572163901526395,9285905595702679959829174737499553262248390280980696611973551077241346813915922492093042549924178,-2675189053447382017732113167792,-23937296022275046312242781918214274503005927237272406850759705982228097427415363605176048216343405,614791,45,35⟩
private def box27857a1 := curve27857a1.asBox
private theorem pass27857a1 : window curve27857a1 box27857a1 qs29 0 36=true := by decide +kernel
private theorem no27857a1 {u v:ℤ} : ¬ Parameters curve27857a1 u v := by
  apply misses (b:=box27857a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤35 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass27857a1
private def shape27857o1 : Shape 27857:=doubleShape curve27857a0 curve27857a1 89 313 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no27857a0 no27857a1
theorem viaConic27857 : PowerfulEuclid.Cube.Primitive.SquareGoal 27857:=squareGoal (by decide +kernel) (clearNorm 27857 89 (by norm_num) (by decide) (by decide) [shape27857o0,shape27857o1] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,0,83,3,5,13,3,59,19,3,7,0,3,43,5,3,0,7,3,5,23,3,0,0,3,11,0,3,167,5]
private def accepted : List ℕ:=[27409,27457,27617,27697,27793,27809,27857]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1713+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1713 {b : ℕ} (lo : 27409≤b) (hi : b<27921) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1713,by omega⟩
  have eq : 16*(1713+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic27409
  · exact viaConic27457
  · exact viaConic27617
  · exact viaConic27697
  · exact viaConic27793
  · exact viaConic27809
  · exact viaConic27857
#print axioms conicRange1713
end PrimeQuartic191889.AllSmall
