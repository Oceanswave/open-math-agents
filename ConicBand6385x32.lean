import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve102161a0 : Chart := ⟨102161,32078959,6097660,90801659796514961,55649216577821,514225062622723128220,44047107036765505,26994958072446,-615272,-153477244643076097884917535,9299463,2319715439513311801065494407,231987,25,3⟩
private def box102161a0 := curve102161a0.asBox
private theorem pass102161a0 : window curve102161a0 box102161a0 qs29 0 4=true := by decide +kernel
private theorem no102161a0 {u v:ℤ} : ¬ Parameters curve102161a0 u v := by
  apply misses (b:=box102161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102161a0
private def shape102161o0 : Shape 102161:=primeShape curve102161a0 (by
  constructor
  · change Nat.Prime 102161;norm_num
  · decide +kernel) no102161a0
theorem viaConic102161 : PowerfulEuclid.Cube.Primitive.SquareGoal 102161:=squareGoal (by decide +kernel) (clearNorm 102161 102161 (by norm_num) (by decide) (by decide) [shape102161o0] (by decide +kernel))
private def curve102241a0 : Chart := ⟨102241,19939985,25906464,1020494354319,699345280,4552876772403175,-94367130976,-64669841,8140,-3427050040412368313,7617,-3206859970248281258,231851,12,11⟩
private def box102241a0 := curve102241a0.asBox
private theorem pass102241a0 : window curve102241a0 box102241a0 qs29 0 12=true := by decide +kernel
private theorem no102241a0 {u v:ℤ} : ¬ Parameters curve102241a0 u v := by
  apply misses (b:=box102241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102241a0
private def shape102241o0 : Shape 102241:=primeShape curve102241a0 (by
  constructor
  · change Nat.Prime 102241;norm_num
  · decide +kernel) no102241a0
theorem viaConic102241 : PowerfulEuclid.Cube.Primitive.SquareGoal 102241:=squareGoal (by decide +kernel) (clearNorm 102241 102241 (by norm_num) (by decide) (by decide) [shape102241o0] (by decide +kernel))
private def curve102337a0 : Chart := ⟨102337,31910527,7312968,226996594487099,11680436980971,1265359665104525276,71716865345675,3690294684974,-133981,-53562292731706394428298,-17360,-6940098982858935276459,231688,14,6⟩
private def box102337a0 := curve102337a0.asBox
private theorem pass102337a0 : window curve102337a0 box102337a0 qs29 0 7=true := by decide +kernel
private theorem no102337a0 {u v:ℤ} : ¬ Parameters curve102337a0 u v := by
  apply misses (b:=box102337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102337a0
private def shape102337o0 : Shape 102337:=primeShape curve102337a0 (by
  constructor
  · change Nat.Prime 102337;norm_num
  · decide +kernel) no102337a0
theorem viaConic102337 : PowerfulEuclid.Cube.Primitive.SquareGoal 102337:=squareGoal (by decide +kernel) (clearNorm 102337 102337 (by norm_num) (by decide) (by decide) [shape102337o0] (by decide +kernel))
private def curve102433a0 : Chart := ⟨102433,24101001,22224356,3675692822318171,87904456500528,17637283655175548049,1394454702431913,33348483852515,389987,2609438290320284650254243,-492552,-3295709982060522132922451,231525,20,6⟩
private def box102433a0 := curve102433a0.asBox
private theorem pass102433a0 : window curve102433a0 box102433a0 qs29 0 7=true := by decide +kernel
private theorem no102433a0 {u v:ℤ} : ¬ Parameters curve102433a0 u v := by
  apply misses (b:=box102433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102433a0
private def shape102433o0 : Shape 102433:=primeShape curve102433a0 (by
  constructor
  · change Nat.Prime 102433;norm_num
  · decide +kernel) no102433a0
theorem viaConic102433 : PowerfulEuclid.Cube.Primitive.SquareGoal 102433:=squareGoal (by decide +kernel) (clearNorm 102433 102433 (by norm_num) (by decide) (by decide) [shape102433o0] (by decide +kernel))
private def curve102481a0 : Chart := ⟨102481,32690240,2764071,214134218651071,2532648575870,1223009805926583450,-42318307201568,-500515056129,38609,-9331698663064332078082,-491301,118746221991301753847387,231443,32,2⟩
private def box102481a0 := curve102481a0.asBox
private theorem pass102481a0 : window curve102481a0 box102481a0 qs29 0 3=true := by decide +kernel
private theorem no102481a0 {u v:ℤ} : ¬ Parameters curve102481a0 u v := by
  apply misses (b:=box102481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102481a0
private def shape102481o0 : Shape 102481:=primeShape curve102481a0 (by
  constructor
  · change Nat.Prime 102481;norm_num
  · decide +kernel) no102481a0
theorem viaConic102481 : PowerfulEuclid.Cube.Primitive.SquareGoal 102481:=squareGoal (by decide +kernel) (clearNorm 102481 102481 (by norm_num) (by decide) (by decide) [shape102481o0] (by decide +kernel))
private def curve102497a0 : Chart := ⟨102497,24691223,21613412,6946317130459344956695017,290354692849785808941803,33198170586830596535187200204,-1430156557188037183160945,-59780263424566667711402,-25838576921,176608547134825859552848223732185770215,-1689559150,11548259321407823699244261679281265769,231416,14,9⟩
private def box102497a0 := curve102497a0.asBox
private theorem pass102497a0 : window curve102497a0 box102497a0 qs29 0 10=true := by decide +kernel
private theorem no102497a0 {u v:ℤ} : ¬ Parameters curve102497a0 u v := by
  apply misses (b:=box102497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102497a0
private def shape102497o0 : Shape 102497:=primeShape curve102497a0 (by
  constructor
  · change Nat.Prime 102497;norm_num
  · decide +kernel) no102497a0
theorem viaConic102497 : PowerfulEuclid.Cube.Primitive.SquareGoal 102497:=squareGoal (by decide +kernel) (clearNorm 102497 102497 (by norm_num) (by decide) (by decide) [shape102497o0] (by decide +kernel))
private def curve102593a0 : Chart := ⟨102593,26322361,19671244,10390248958196599,409791611091933,51669682945518307256,331153873296796,13060714887931,461907,760666387298195712317390,-1331128,-2192095653002601523998603,231254,12,12⟩
private def box102593a0 := curve102593a0.asBox
private theorem pass102593a0 : window curve102593a0 box102593a0 qs29 0 13=true := by decide +kernel
private theorem no102593a0 {u v:ℤ} : ¬ Parameters curve102593a0 u v := by
  apply misses (b:=box102593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass102593a0
private def shape102593o0 : Shape 102593:=primeShape curve102593a0 (by
  constructor
  · change Nat.Prime 102593;norm_num
  · decide +kernel) no102593a0
theorem viaConic102593 : PowerfulEuclid.Cube.Primitive.SquareGoal 102593:=squareGoal (by decide +kernel) (clearNorm 102593 102593 (by norm_num) (by decide) (by decide) [shape102593o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,7,179,3,0,293,3,11,5,3,0,19,3,5,13,3,0,53,3,0,0,3,7,5,3,67,0,3,5,7,3]
private def accepted : List ℕ:=[102161,102241,102337,102433,102481,102497,102593]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6385+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6385 {b : ℕ} (lo : 102161≤b) (hi : b<102673) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6385,by omega⟩
  have eq : 16*(6385+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic102161
  · exact viaConic102241
  · exact viaConic102337
  · exact viaConic102433
  · exact viaConic102481
  · exact viaConic102497
  · exact viaConic102593
#print axioms conicRange6385
end PrimeQuartic191889.AllSmall
