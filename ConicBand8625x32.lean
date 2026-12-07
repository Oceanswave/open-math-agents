import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve138113a0 : Chart := ⟨138113,50564761,8816924,243281817853,20436626000,1698215663214607,62395143113,5241436517,-444,-193382399734966043,10057,4380285572375120483,185034,14,4⟩
private def box138113a0 := curve138113a0.asBox
private theorem pass138113a0 : window curve138113a0 box138113a0 qs29 0 5=true := by decide +kernel
private theorem no138113a0 {u v:ℤ} : ¬ Parameters curve138113a0 u v := by
  apply misses (b:=box138113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138113a0
private def shape138113o0 : Shape 138113:=primeShape curve138113a0 (by
  constructor
  · change Nat.Prime 138113;norm_num
  · decide +kernel) no138113a0
theorem viaConic138113 : PowerfulEuclid.Cube.Primitive.SquareGoal 138113:=squareGoal (by decide +kernel) (clearNorm 138113 138113 (by norm_num) (by decide) (by decide) [shape138113o0] (by decide +kernel))
private def curve138209a0 : Chart := ⟨138209,5152552,51122225,145523975552977,65338712802,328853413805295310,-2331268038546,-1046714483,35759,-188384591945200806489,70654,-372217482572113811395,184937,19,9⟩
private def box138209a0 := curve138209a0.asBox
private theorem pass138209a0 : window curve138209a0 box138209a0 qs29 0 10=true := by decide +kernel
private theorem no138209a0 {u v:ℤ} : ¬ Parameters curve138209a0 u v := by
  apply misses (b:=box138209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138209a0
private def shape138209o0 : Shape 138209:=primeShape curve138209a0 (by
  constructor
  · change Nat.Prime 138209;norm_num
  · decide +kernel) no138209a0
theorem viaConic138209 : PowerfulEuclid.Cube.Primitive.SquareGoal 138209:=squareGoal (by decide +kernel) (clearNorm 138209 138209 (by norm_num) (by decide) (by decide) [shape138209o0] (by decide +kernel))
private def curve138241a0 : Chart := ⟨138241,47750175,19020664,24136136,1910007,160900899687,-9109791,-720901,1,-60729421141,-273,16579131971494,184905,42,1⟩
private def box138241a0 := curve138241a0.asBox
private theorem pass138241a0 : window curve138241a0 box138241a0 qs29 0 2=true := by decide +kernel
private theorem no138241a0 {u v:ℤ} : ¬ Parameters curve138241a0 u v := by
  apply misses (b:=box138241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138241a0
private def shape138241o0 : Shape 138241:=primeShape curve138241a0 (by
  constructor
  · change Nat.Prime 138241;norm_num
  · decide +kernel) no138241a0
theorem viaConic138241 : PowerfulEuclid.Cube.Primitive.SquareGoal 138241:=squareGoal (by decide +kernel) (clearNorm 138241 138241 (by norm_num) (by decide) (by decide) [shape138241o0] (by decide +kernel))
private def curve138289a0 : Chart := ⟨138289,45467263,24028020,958844284163603767915899364,76837463392088271655756729,6163831967904735358318653184065,287649304827466535844532107,23050920044561565881176261,167639989101,309987127648971218930750068779646607774059,354684558703,655855730863502131709083877112867045333876,184857,15,4⟩
private def box138289a0 := curve138289a0.asBox
private theorem pass138289a0 : window curve138289a0 box138289a0 qs29 0 5=true := by decide +kernel
private theorem no138289a0 {u v:ℤ} : ¬ Parameters curve138289a0 u v := by
  apply misses (b:=box138289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138289a0
private def shape138289o0 : Shape 138289:=primeShape curve138289a0 (by
  constructor
  · change Nat.Prime 138289;norm_num
  · decide +kernel) no138289a0
theorem viaConic138289 : PowerfulEuclid.Cube.Primitive.SquareGoal 138289:=squareGoal (by decide +kernel) (clearNorm 138289 138289 (by norm_num) (by decide) (by decide) [shape138289o0] (by decide +kernel))
private def curve138337a0 : Chart := ⟨138337,8747497,50703588,3818137263241923013,43391672880548112,10521662246112495474463,-928488965446231554,-10551922752937619,7215566,-18462051979222941737707091875,12370273,-31651103062902912558561742839,184809,16,9⟩
private def box138337a0 := curve138337a0.asBox
private theorem pass138337a0 : window curve138337a0 box138337a0 qs29 0 10=true := by decide +kernel
private theorem no138337a0 {u v:ℤ} : ¬ Parameters curve138337a0 u v := by
  apply misses (b:=box138337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138337a0
private def shape138337o0 : Shape 138337:=primeShape curve138337a0 (by
  constructor
  · change Nat.Prime 138337;norm_num
  · decide +kernel) no138337a0
theorem viaConic138337 : PowerfulEuclid.Cube.Primitive.SquareGoal 138337:=squareGoal (by decide +kernel) (clearNorm 138337 138337 (by norm_num) (by decide) (by decide) [shape138337o0] (by decide +kernel))
private def curve138401a0 : Chart := ⟨138401,48923849,16046980,585708228539430678495,234667180858496,4096769946406571997198979,-11164401599313214946,-4473078098657,-21341384,1666549746894829594168564123721,427309511,-33368621144851871008576462861048,184745,12,5⟩
private def box138401a0 := curve138401a0.asBox
private theorem pass138401a0 : window curve138401a0 box138401a0 qs29 0 6=true := by decide +kernel
private theorem no138401a0 {u v:ℤ} : ¬ Parameters curve138401a0 u v := by
  apply misses (b:=box138401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138401a0
private def shape138401o0 : Shape 138401:=primeShape curve138401a0 (by
  constructor
  · change Nat.Prime 138401;norm_num
  · decide +kernel) no138401a0
theorem viaConic138401 : PowerfulEuclid.Cube.Primitive.SquareGoal 138401:=squareGoal (by decide +kernel) (clearNorm 138401 138401 (by norm_num) (by decide) (by decide) [shape138401o0] (by decide +kernel))
private def curve138433a0 : Chart := ⟨138433,51424164,2905721,2480010721771,1537500456000,13136240234635518,-477683802897,-296143503869,-9663,24449502077075321947,-12458,31521462990396808529,184713,15,7⟩
private def box138433a0 := curve138433a0.asBox
private theorem pass138433a0 : window curve138433a0 box138433a0 qs29 0 8=true := by decide +kernel
private theorem no138433a0 {u v:ℤ} : ¬ Parameters curve138433a0 u v := by
  apply misses (b:=box138433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138433a0
private def shape138433o0 : Shape 138433:=primeShape curve138433a0 (by
  constructor
  · change Nat.Prime 138433;norm_num
  · decide +kernel) no138433a0
theorem viaConic138433 : PowerfulEuclid.Cube.Primitive.SquareGoal 138433:=squareGoal (by decide +kernel) (clearNorm 138433 138433 (by norm_num) (by decide) (by decide) [shape138433o0] (by decide +kernel))
private def curve138449a0 : Chart := ⟨138449,46496432,22178585,62527596141915728579709,13203929657947005496,426322041827040277945973680,-14424498998657197300972,-3046016189349723979,908795457,-89378474898206762198602378966609769,-4493182963,441896840018584933531586339767585964,184697,15,4⟩
private def box138449a0 := curve138449a0.asBox
private theorem pass138449a0 : window curve138449a0 box138449a0 qs29 0 5=true := by decide +kernel
private theorem no138449a0 {u v:ℤ} : ¬ Parameters curve138449a0 u v := by
  apply misses (b:=box138449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138449a0
private def shape138449o0 : Shape 138449:=primeShape curve138449a0 (by
  constructor
  · change Nat.Prime 138449;norm_num
  · decide +kernel) no138449a0
theorem viaConic138449 : PowerfulEuclid.Cube.Primitive.SquareGoal 138449:=squareGoal (by decide +kernel) (clearNorm 138449 138449 (by norm_num) (by decide) (by decide) [shape138449o0] (by decide +kernel))
private def curve138497a0 : Chart := ⟨138497,28000807,43272668,560867760741761905077484,4453085906862150675861,2931139317627693040929061841,203146418405730201804027,1612908632216058903922,6169276021,6549669041560037540547334041641731278,-4230392787,-4491235693837791738996121334646430085,184649,9,9⟩
private def box138497a0 := curve138497a0.asBox
private theorem pass138497a0 : window curve138497a0 box138497a0 qs29 0 10=true := by decide +kernel
private theorem no138497a0 {u v:ℤ} : ¬ Parameters curve138497a0 u v := by
  apply misses (b:=box138497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass138497a0
private def shape138497o0 : Shape 138497:=primeShape curve138497a0 (by
  constructor
  · change Nat.Prime 138497;norm_num
  · decide +kernel) no138497a0
theorem viaConic138497 : PowerfulEuclid.Cube.Primitive.SquareGoal 138497:=squareGoal (by decide +kernel) (clearNorm 138497 138497 (by norm_num) (by decide) (by decide) [shape138497o0] (by decide +kernel))
private def ws : Array ℕ:=#[59,11,3,127,5,3,197,0,3,5,23,3,11,0,3,0,7,3,0,5,3,0,31,3,5,0,3,0,0,3,7,0]
private def accepted : List ℕ:=[138113,138209,138241,138289,138337,138401,138433,138449,138497]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8625+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8625 {b : ℕ} (lo : 138001≤b) (hi : b<138513) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8625,by omega⟩
  have eq : 16*(8625+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic138113
  · exact viaConic138209
  · exact viaConic138241
  · exact viaConic138289
  · exact viaConic138337
  · exact viaConic138401
  · exact viaConic138433
  · exact viaConic138449
  · exact viaConic138497
#print axioms conicRange8625
end PrimeQuartic191889.AllSmall
