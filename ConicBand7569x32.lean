import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape121153o0 : Shape 121153:=badShape 121153 97 2542841 42093036 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape121153o1 : Shape 121153:=badShape 121153 97 22823929 35459244 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic121153 : PowerfulEuclid.Cube.Primitive.SquareGoal 121153:=squareGoal (by decide +kernel) (clearNorm 121153 97 (by norm_num) (by decide) (by decide) [shape121153o0,shape121153o1] (by decide +kernel))
private def curve121169a0 : Chart := ⟨121169,39515047,14749760,2237571361889284873372,74030354511228587,14065422518474886977026655,231251246083473215781,7650979101854434,-327787195,-476487984028161128121417743291799,522197324,759092343975366340182463481018825,204119,10,7⟩
private def box121169a0 := curve121169a0.asBox
private theorem pass121169a0 : window curve121169a0 box121169a0 qs29 0 8=true := by decide +kernel
private theorem no121169a0 {u v:ℤ} : ¬ Parameters curve121169a0 u v := by
  apply misses (b:=box121169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121169a0
private def shape121169o0 : Shape 121169:=primeShape curve121169a0 (by
  constructor
  · change Nat.Prime 121169;norm_num
  · decide +kernel) no121169a0
theorem viaConic121169 : PowerfulEuclid.Cube.Primitive.SquareGoal 121169:=squareGoal (by decide +kernel) (clearNorm 121169 121169 (by norm_num) (by decide) (by decide) [shape121169o0] (by decide +kernel))
private def curve121313a0 : Chart := ⟨121313,29300744,30443569,364190628735,81321047324,1374508641742456,-111517822799,-24901096925,5038,-2120416394110699029,-2423,1019803279660624007,203937,12,12⟩
private def box121313a0 := curve121313a0.asBox
private theorem pass121313a0 : window curve121313a0 box121313a0 qs29 0 13=true := by decide +kernel
private theorem no121313a0 {u v:ℤ} : ¬ Parameters curve121313a0 u v := by
  apply misses (b:=box121313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121313a0
private def shape121313o0 : Shape 121313:=primeShape curve121313a0 (by
  constructor
  · change Nat.Prime 121313;norm_num
  · decide +kernel) no121313a0
theorem viaConic121313 : PowerfulEuclid.Cube.Primitive.SquareGoal 121313:=squareGoal (by decide +kernel) (clearNorm 121313 121313 (by norm_num) (by decide) (by decide) [shape121313o0] (by decide +kernel))
private def shape121393o0 : Shape 121393:=badShape 121393 233 926271 42284996 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape121393o1 : Shape 121393:=badShape 121393 233 6171391 41842476 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic121393 : PowerfulEuclid.Cube.Primitive.SquareGoal 121393:=squareGoal (by decide +kernel) (clearNorm 121393 233 (by norm_num) (by decide) (by decide) [shape121393o0,shape121393o1] (by decide +kernel))
private def curve121441a0 : Chart := ⟨121441,31436064,28333295,31977549158574843,1437133053198128,171686576140976657640,12136812645247270,545451889588627,1483675,96679543535016979396103113,575752,37517273357961208432618437,203776,14,7⟩
private def box121441a0 := curve121441a0.asBox
private theorem pass121441a0 : window curve121441a0 box121441a0 qs29 0 8=true := by decide +kernel
private theorem no121441a0 {u v:ℤ} : ¬ Parameters curve121441a0 u v := by
  apply misses (b:=box121441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121441a0
private def shape121441o0 : Shape 121441:=primeShape curve121441a0 (by
  constructor
  · change Nat.Prime 121441;norm_num
  · decide +kernel) no121441a0
theorem viaConic121441 : PowerfulEuclid.Cube.Primitive.SquareGoal 121441:=squareGoal (by decide +kernel) (clearNorm 121441 121441 (by norm_num) (by decide) (by decide) [shape121441o0] (by decide +kernel))
private def curve121553a0 : Chart := ⟨121553,36960689,20733284,36693867539781,6806306000,223058263648153373,-16465324809902,-3054135379,43196,-4323531856132045764471,16321,-1633585596442520578802,203635,15,5⟩
private def box121553a0 := curve121553a0.asBox
private theorem pass121553a0 : window curve121553a0 box121553a0 qs29 0 6=true := by decide +kernel
private theorem no121553a0 {u v:ℤ} : ¬ Parameters curve121553a0 u v := by
  apply misses (b:=box121553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass121553a0
private def shape121553o0 : Shape 121553:=primeShape curve121553a0 (by
  constructor
  · change Nat.Prime 121553;norm_num
  · decide +kernel) no121553a0
theorem viaConic121553 : PowerfulEuclid.Cube.Primitive.SquareGoal 121553:=squareGoal (by decide +kernel) (clearNorm 121553 121553 (by norm_num) (by decide) (by decide) [shape121553o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,7,3,0,0,3,19,43,3,29,5,3,11,0,3,5,157,3,0,167,3,0,7,3,31,5,3,13,0,3,5,23]
private def accepted : List ℕ:=[121153,121169,121313,121393,121441,121553]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7569+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7569 {b : ℕ} (lo : 121105≤b) (hi : b<121617) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7569,by omega⟩
  have eq : 16*(7569+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic121153
  · exact viaConic121169
  · exact viaConic121313
  · exact viaConic121393
  · exact viaConic121441
  · exact viaConic121553
#print axioms conicRange7569
end PrimeQuartic191889.AllSmall
