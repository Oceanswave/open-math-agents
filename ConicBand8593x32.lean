import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def shape137521o0 : Shape 137521:=badShape 137521 113 21920265 46046744 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape137521o1 : Shape 137521:=badShape 137521 113 33898231 38101320 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic137521 : PowerfulEuclid.Cube.Primitive.SquareGoal 137521:=squareGoal (by decide +kernel) (clearNorm 137521 113 (by norm_num) (by decide) (by decide) [shape137521o0,shape137521o1] (by decide +kernel))
private def curve137537a0 : Chart := ⟨137537,42723772,27863737,6228165638638547,190484275965732,39869708578639434418,2627675990130314,80365710787667,234829,3950085068338010856277620,-1482141,-24931260761113694426728249,185615,16,4⟩
private def box137537a0 := curve137537a0.asBox
private theorem pass137537a0 : window curve137537a0 box137537a0 qs29 0 5=true := by decide +kernel
private theorem no137537a0 {u v:ℤ} : ¬ Parameters curve137537a0 u v := by
  apply misses (b:=box137537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137537a0
private def shape137537o0 : Shape 137537:=primeShape curve137537a0 (by
  constructor
  · change Nat.Prime 137537;norm_num
  · decide +kernel) no137537a0
theorem viaConic137537 : PowerfulEuclid.Cube.Primitive.SquareGoal 137537:=squareGoal (by decide +kernel) (clearNorm 137537 137537 (by norm_num) (by decide) (by decide) [shape137537o0] (by decide +kernel))
private def curve137633a0 : Chart := ⟨137633,47397296,18990961,439811150193,42857201750,2892276048570802,68502227416,6675169057,3106,1399199528910929811,7035,3169146389532643664,185518,9,8⟩
private def box137633a0 := curve137633a0.asBox
private theorem pass137633a0 : window curve137633a0 box137633a0 qs29 0 9=true := by decide +kernel
private theorem no137633a0 {u v:ℤ} : ¬ Parameters curve137633a0 u v := by
  apply misses (b:=box137633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137633a0
private def shape137633o0 : Shape 137633:=primeShape curve137633a0 (by
  constructor
  · change Nat.Prime 137633;norm_num
  · decide +kernel) no137633a0
theorem viaConic137633 : PowerfulEuclid.Cube.Primitive.SquareGoal 137633:=squareGoal (by decide +kernel) (clearNorm 137633 137633 (by norm_num) (by decide) (by decide) [shape137633o0] (by decide +kernel))
private def curve137713a0 : Chart := ⟨137713,50040801,10374364,103601361475483670219,21889832554545750000,682691684688854833382181,-14858681431608396976,-3139476584930926621,-75084362,7351719302792431737052082366495,-55371373,5421565567890417438578605397778,185437,13,5⟩
private def box137713a0 := curve137713a0.asBox
private theorem pass137713a0 : window curve137713a0 box137713a0 qs29 0 6=true := by decide +kernel
private theorem no137713a0 {u v:ℤ} : ¬ Parameters curve137713a0 u v := by
  apply misses (b:=box137713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137713a0
private def shape137713o0 : Shape 137713:=primeShape curve137713a0 (by
  constructor
  · change Nat.Prime 137713;norm_num
  · decide +kernel) no137713a0
theorem viaConic137713 : PowerfulEuclid.Cube.Primitive.SquareGoal 137713:=squareGoal (by decide +kernel) (clearNorm 137713 137713 (by norm_num) (by decide) (by decide) [shape137713o0] (by decide +kernel))
private def curve137777a0 : Chart := ⟨137777,44178433,25760788,10691184734563,223515356233,70173590288496344,885457992213,18511836010,24028,139647591098958593011,-6221,-36155637765382945194,185372,13,5⟩
private def box137777a0 := curve137777a0.asBox
private theorem pass137777a0 : window curve137777a0 box137777a0 qs29 0 6=true := by decide +kernel
private theorem no137777a0 {u v:ℤ} : ¬ Parameters curve137777a0 u v := by
  apply misses (b:=box137777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137777a0
private def shape137777o0 : Shape 137777:=primeShape curve137777a0 (by
  constructor
  · change Nat.Prime 137777;norm_num
  · decide +kernel) no137777a0
theorem viaConic137777 : PowerfulEuclid.Cube.Primitive.SquareGoal 137777:=squareGoal (by decide +kernel) (clearNorm 137777 137777 (by norm_num) (by decide) (by decide) [shape137777o0] (by decide +kernel))
private def curve137873a0 : Chart := ⟨137873,33854564,38401711,5206358945205,1895574693376,6168073589480174,-2110241867086,-768314501987,-629,1572527758755325490,-11117,27792990610624727301,185275,21,20⟩
private def box137873a0 := curve137873a0.asBox
private theorem pass137873a0 : window curve137873a0 box137873a0 qs29 0 21=true := by decide +kernel
private theorem no137873a0 {u v:ℤ} : ¬ Parameters curve137873a0 u v := by
  apply misses (b:=box137873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass137873a0
private def shape137873o0 : Shape 137873:=primeShape curve137873a0 (by
  constructor
  · change Nat.Prime 137873;norm_num
  · decide +kernel) no137873a0
theorem viaConic137873 : PowerfulEuclid.Cube.Primitive.SquareGoal 137873:=squareGoal (by decide +kernel) (clearNorm 137873 137873 (by norm_num) (by decide) (by decide) [shape137873o0] (by decide +kernel))
private def ws : Array ℕ:=#[11,3,0,0,3,47,5,3,19,0,3,5,131,3,0,43,3,13,0,3,7,5,3,31,0,3,5,7,3,29,13,3]
private def accepted : List ℕ:=[137521,137537,137633,137713,137777,137873]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8593+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8593 {b : ℕ} (lo : 137489≤b) (hi : b<138001) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8593,by omega⟩
  have eq : 16*(8593+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic137521
  · exact viaConic137537
  · exact viaConic137633
  · exact viaConic137713
  · exact viaConic137777
  · exact viaConic137873
#print axioms conicRange8593
end PrimeQuartic191889.AllSmall
