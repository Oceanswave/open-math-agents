import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve95569a0 : Chart := ⟨95569,18946575,22669372,8240228,757863,31503607047,3266645,300437,1,12488865653,-167,-2085640564050,243888,69,2⟩
private def box95569a0 := curve95569a0.asBox
private theorem pass95569a0 : window curve95569a0 box95569a0 qs29 0 3=true := by decide +kernel
private theorem no95569a0 {u v:ℤ} : ¬ Parameters curve95569a0 u v := by
  apply misses (b:=box95569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95569a0
private def shape95569o0 : Shape 95569:=primeShape curve95569a0 (by
  constructor
  · change Nat.Prime 95569;norm_num
  · decide +kernel) no95569a0
theorem viaConic95569 : PowerfulEuclid.Cube.Primitive.SquareGoal 95569:=squareGoal (by decide +kernel) (clearNorm 95569 95569 (by norm_num) (by decide) (by decide) [shape95569o0] (by decide +kernel))
private def curve95617a0 : Chart := ⟨95617,29489887,2129688,3371595839,1296351,18308803848076,793933678,305261,553,2384151333721762,-383,-1651229585561365,243796,13,6⟩
private def box95617a0 := curve95617a0.asBox
private theorem pass95617a0 : window curve95617a0 box95617a0 qs29 0 7=true := by decide +kernel
private theorem no95617a0 {u v:ℤ} : ¬ Parameters curve95617a0 u v := by
  apply misses (b:=box95617a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95617a0
private def shape95617o0 : Shape 95617:=primeShape curve95617a0 (by
  constructor
  · change Nat.Prime 95617;norm_num
  · decide +kernel) no95617a0
theorem viaConic95617 : PowerfulEuclid.Cube.Primitive.SquareGoal 95617:=squareGoal (by decide +kernel) (clearNorm 95617 95617 (by norm_num) (by decide) (by decide) [shape95617o0] (by decide +kernel))
private def curve95633a0 : Chart := ⟨95633,28992836,5834671,45930610174825100694873843,922405593617151941586944,246261721085319414087684372502,-1538051415329672417413481,-30888055337624730201541,23261093755,-191820792468321406631711216860037985753,-185869593732,1532759084373381621780705230888770351289,243765,31,3⟩
private def box95633a0 := curve95633a0.asBox
private theorem pass95633a0 : window curve95633a0 box95633a0 qs29 0 4=true := by decide +kernel
private theorem no95633a0 {u v:ℤ} : ¬ Parameters curve95633a0 u v := by
  apply misses (b:=box95633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95633a0
private def shape95633o0 : Shape 95633:=primeShape curve95633a0 (by
  constructor
  · change Nat.Prime 95633;norm_num
  · decide +kernel) no95633a0
theorem viaConic95633 : PowerfulEuclid.Cube.Primitive.SquareGoal 95633:=squareGoal (by decide +kernel) (clearNorm 95633 95633 (by norm_num) (by decide) (by decide) [shape95633o0] (by decide +kernel))
private def curve95713a0 : Chart := ⟨95713,26675119,12855456,8778574407737663,142961965890625,44976239136721081656,-3313276667317585,-53957798145648,-79967,1357461898237751021041264,8006795,-135917555235291228713320337,243612,83,1⟩
private def box95713a0 := curve95713a0.asBox
private theorem pass95713a0 : window curve95713a0 box95713a0 qs29 0 2=true := by decide +kernel
private theorem no95713a0 {u v:ℤ} : ¬ Parameters curve95713a0 u v := by
  apply misses (b:=box95713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95713a0
private def shape95713o0 : Shape 95713:=primeShape curve95713a0 (by
  constructor
  · change Nat.Prime 95713;norm_num
  · decide +kernel) no95713a0
theorem viaConic95713 : PowerfulEuclid.Cube.Primitive.SquareGoal 95713:=squareGoal (by decide +kernel) (clearNorm 95713 95713 (by norm_num) (by decide) (by decide) [shape95713o0] (by decide +kernel))
private def curve95857a0 : Chart := ⟨95857,9852183,27995048,8533516451096,119871510561,25691041194320403,1421161190887,19963251923,12261,52459350239029775030,4016,17182672747732124339,243338,34,5⟩
private def box95857a0 := curve95857a0.asBox
private theorem pass95857a0 : window curve95857a0 box95857a0 qs29 0 6=true := by decide +kernel
private theorem no95857a0 {u v:ℤ} : ¬ Parameters curve95857a0 u v := by
  apply misses (b:=box95857a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95857a0
private def shape95857o0 : Shape 95857:=primeShape curve95857a0 (by
  constructor
  · change Nat.Prime 95857;norm_num
  · decide +kernel) no95857a0
theorem viaConic95857 : PowerfulEuclid.Cube.Primitive.SquareGoal 95857:=squareGoal (by decide +kernel) (clearNorm 95857 95857 (by norm_num) (by decide) (by decide) [shape95857o0] (by decide +kernel))
private def curve95873a0 : Chart := ⟨95873,15603604,25253849,316176253536449084,32874425293480375,1008962900875001730518,100365819353606365,10435535855252689,-1354147,-433708161698640495410625325,-9086576,-2910261716855692888753066117,243307,24,8⟩
private def box95873a0 := curve95873a0.asBox
private theorem pass95873a0 : window curve95873a0 box95873a0 qs29 0 9=true := by decide +kernel
private theorem no95873a0 {u v:ℤ} : ¬ Parameters curve95873a0 u v := by
  apply misses (b:=box95873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass95873a0
private def shape95873o0 : Shape 95873:=primeShape curve95873a0 (by
  constructor
  · change Nat.Prime 95873;norm_num
  · decide +kernel) no95873a0
theorem viaConic95873 : PowerfulEuclid.Cube.Primitive.SquareGoal 95873:=squareGoal (by decide +kernel) (clearNorm 95873 95873 (by norm_num) (by decide) (by decide) [shape95873o0] (by decide +kernel))
private def curve96001a0 : Chart := ⟨96001,28881424,7115265,233914522403251,42109116192000,1178513653117790132,-98614543438045,-17752515855749,106967,-53145710422680083500619,-192902,95841837500872544499111,243064,15,8⟩
private def box96001a0 := curve96001a0.asBox
private theorem pass96001a0 : window curve96001a0 box96001a0 qs29 0 9=true := by decide +kernel
private theorem no96001a0 {u v:ℤ} : ¬ Parameters curve96001a0 u v := by
  apply misses (b:=box96001a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass96001a0
private def shape96001o0 : Shape 96001:=primeShape curve96001a0 (by
  constructor
  · change Nat.Prime 96001;norm_num
  · decide +kernel) no96001a0
theorem viaConic96001 : PowerfulEuclid.Cube.Primitive.SquareGoal 96001:=squareGoal (by decide +kernel) (clearNorm 96001 96001 (by norm_num) (by decide) (by decide) [shape96001o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,59,13,3,0,5,3,0,0,3,5,163,3,0,29,3,43,11,3,7,5,3,0,0,3,5,7,3,11,19,3,0]
private def accepted : List ℕ:=[95569,95617,95633,95713,95857,95873,96001]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5969+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5969 {b : ℕ} (lo : 95505≤b) (hi : b<96017) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5969,by omega⟩
  have eq : 16*(5969+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic95569
  · exact viaConic95617
  · exact viaConic95633
  · exact viaConic95713
  · exact viaConic95857
  · exact viaConic95873
  · exact viaConic96001
#print axioms conicRange5969
end PrimeQuartic191889.AllSmall
