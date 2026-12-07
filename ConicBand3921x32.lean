import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve62753a0 : Chart := ⟨62753,6733001,14205076,2212511689726137,72719037875,5740633171668605012,1018337029572451,33469874698,240346,635042303889139319339979,-636739,-1682392057850210451004880,334350,39,8⟩
private def box62753a0 := curve62753a0.asBox
private theorem pass62753a0 : window curve62753a0 box62753a0 qs29 0 9=true := by decide +kernel
private theorem no62753a0 {u v:ℤ} : ¬ Parameters curve62753a0 u v := by
  apply misses (b:=box62753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62753a0
private def shape62753o0 : Shape 62753:=primeShape curve62753a0 (by
  constructor
  · change Nat.Prime 62753;norm_num
  · decide +kernel) no62753a0
theorem viaConic62753 : PowerfulEuclid.Cube.Primitive.SquareGoal 62753:=squareGoal (by decide +kernel) (clearNorm 62753 62753 (by norm_num) (by decide) (by decide) [shape62753o0] (by decide +kernel))
private def curve62801a0 : Chart := ⟨62801,14677049,5680600,32813796889779210855,3326498479043079977,120003752000151079974548,-6582231609274499243,-667273693151339342,23308916,-561091352885956706326937701615,120151165,-2892274343460408472223437406161,334159,22,11⟩
private def box62801a0 := curve62801a0.asBox
private theorem pass62801a0 : window curve62801a0 box62801a0 qs29 0 12=true := by decide +kernel
private theorem no62801a0 {u v:ℤ} : ¬ Parameters curve62801a0 u v := by
  apply misses (b:=box62801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62801a0
private def shape62801o0 : Shape 62801:=primeShape curve62801a0 (by
  constructor
  · change Nat.Prime 62801;norm_num
  · decide +kernel) no62801a0
theorem viaConic62801 : PowerfulEuclid.Cube.Primitive.SquareGoal 62801:=squareGoal (by decide +kernel) (clearNorm 62801 62801 (by norm_num) (by decide) (by decide) [shape62801o0] (by decide +kernel))
private def shape62849o0 : Shape 62849:=badShape 62849 17 6205768 14482465 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape62849o1 : Shape 62849:=badShape 62849 17 7633343 13783520 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic62849 : PowerfulEuclid.Cube.Primitive.SquareGoal 62849:=squareGoal (by decide +kernel) (clearNorm 62849 17 (by norm_num) (by decide) (by decide) [shape62849o0,shape62849o1] (by decide +kernel))
private def curve62897a0 : Chart := ⟨62897,9510527,12584612,18471057571258074785617111,197648511080797732066691,56147507003884522147847435716,-1996104799461329734858358,-21359206967589711497607,26829344639,-162791647808226667995961697881648754108,66958552557,-406282495986232994395006743100316758645,333776,21,14⟩
private def box62897a0 := curve62897a0.asBox
private theorem pass62897a0 : window curve62897a0 box62897a0 qs29 0 15=true := by decide +kernel
private theorem no62897a0 {u v:ℤ} : ¬ Parameters curve62897a0 u v := by
  apply misses (b:=box62897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62897a0
private def shape62897o0 : Shape 62897:=primeShape curve62897a0 (by
  constructor
  · change Nat.Prime 62897;norm_num
  · decide +kernel) no62897a0
theorem viaConic62897 : PowerfulEuclid.Cube.Primitive.SquareGoal 62897:=squareGoal (by decide +kernel) (clearNorm 62897 62897 (by norm_num) (by decide) (by decide) [shape62897o0] (by decide +kernel))
private def curve62929a0 : Chart := ⟨62929,12225383,9987120,106734256743816,231362463619,372532042947277585,-43232509440667,-93712929642,55725,-8408534802252804785531,122479,-18481272930374540642926,333649,43,6⟩
private def box62929a0 := curve62929a0.asBox
private theorem pass62929a0 : window curve62929a0 box62929a0 qs29 0 7=true := by decide +kernel
private theorem no62929a0 {u v:ℤ} : ¬ Parameters curve62929a0 u v := by
  apply misses (b:=box62929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass62929a0
private def shape62929o0 : Shape 62929:=primeShape curve62929a0 (by
  constructor
  · change Nat.Prime 62929;norm_num
  · decide +kernel) no62929a0
theorem viaConic62929 : PowerfulEuclid.Cube.Primitive.SquareGoal 62929:=squareGoal (by decide +kernel) (clearNorm 62929 62929 (by norm_num) (by decide) (by decide) [shape62929o0] (by decide +kernel))
private def curve63073a0 : Chart := ⟨63073,12191876,10113129,3539881,4672,12346605486,18942,25,17,1123139399,19,1255273446,333077,22,11⟩
private def box63073a0 := curve63073a0.asBox
private theorem pass63073a0 : window curve63073a0 box63073a0 qs29 0 12=true := by decide +kernel
private theorem no63073a0 {u v:ℤ} : ¬ Parameters curve63073a0 u v := by
  apply misses (b:=box63073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass63073a0
private def shape63073o0 : Shape 63073:=primeShape curve63073a0 (by
  constructor
  · change Nat.Prime 63073;norm_num
  · decide +kernel) no63073a0
theorem viaConic63073 : PowerfulEuclid.Cube.Primitive.SquareGoal 63073:=squareGoal (by decide +kernel) (clearNorm 63073 63073 (by norm_num) (by decide) (by decide) [shape63073o0] (by decide +kernel))
private def ws : Array ℕ:=#[43,0,3,5,0,3,19,0,3,7,0,3,0,5,3,71,7,3,5,11,3,0,13,3,47,19,3,181,5,3,7,37]
private def accepted : List ℕ:=[62753,62801,62849,62897,62929,63073]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3921+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3921 {b : ℕ} (lo : 62737≤b) (hi : b<63249) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3921,by omega⟩
  have eq : 16*(3921+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic62753
  · exact viaConic62801
  · exact viaConic62849
  · exact viaConic62897
  · exact viaConic62929
  · exact viaConic63073
#print axioms conicRange3921
end PrimeQuartic191889.AllSmall
