import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve105361a0 : Chart := ⟨105361,29016559,18100980,1122865978880968866143764,88751625552647406402559,5722637683147218934726634415,-273806441200858932428847,-21641733920533753531748,8525201106,-11896429079947425819500612969467977313,8737331419,-12192444762502463185986281247016420341,226682,11,10⟩
private def box105361a0 := curve105361a0.asBox
private theorem pass105361a0 : window curve105361a0 box105361a0 qs29 0 11=true := by decide +kernel
private theorem no105361a0 {u v:ℤ} : ¬ Parameters curve105361a0 u v := by
  apply misses (b:=box105361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105361a0
private def shape105361o0 : Shape 105361:=primeShape curve105361a0 (by
  constructor
  · change Nat.Prime 105361;norm_num
  · decide +kernel) no105361a0
theorem viaConic105361 : PowerfulEuclid.Cube.Primitive.SquareGoal 105361:=squareGoal (by decide +kernel) (clearNorm 105361 105361 (by norm_num) (by decide) (by decide) [shape105361o0] (by decide +kernel))
private def curve105601a0 : Chart := ⟨105601,33404724,7857575,178807891716,536984375,1032717791976462,14055894997,42211761,-150,-12177124320058139,-61709,-5009587764443117997,226296,115,0⟩
private def box105601a0 := curve105601a0.asBox
private theorem pass105601a0 : window curve105601a0 box105601a0 qs29 0 1=true := by decide +kernel
private theorem no105601a0 {u v:ℤ} : ¬ Parameters curve105601a0 u v := by
  apply misses (b:=box105601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤0 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105601a0
private def shape105601o0 : Shape 105601:=primeShape curve105601a0 (by
  constructor
  · change Nat.Prime 105601;norm_num
  · decide +kernel) no105601a0
theorem viaConic105601 : PowerfulEuclid.Cube.Primitive.SquareGoal 105601:=squareGoal (by decide +kernel) (clearNorm 105601 105601 (by norm_num) (by decide) (by decide) [shape105601o0] (by decide +kernel))
private def curve105649a0 : Chart := ⟨105649,29648960,17325207,1167239742028893,114781124558848,5946613028347827352,124967997643097,12288792770549,56279,35830658956497264165158,929685,591894421933068445341689,226219,26,4⟩
private def box105649a0 := curve105649a0.asBox
private theorem pass105649a0 : window curve105649a0 box105649a0 qs29 0 5=true := by decide +kernel
private theorem no105649a0 {u v:ℤ} : ¬ Parameters curve105649a0 u v := by
  apply misses (b:=box105649a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass105649a0
private def shape105649o0 : Shape 105649:=primeShape curve105649a0 (by
  constructor
  · change Nat.Prime 105649;norm_num
  · decide +kernel) no105649a0
theorem viaConic105649 : PowerfulEuclid.Cube.Primitive.SquareGoal 105649:=squareGoal (by decide +kernel) (clearNorm 105649 105649 (by norm_num) (by decide) (by decide) [shape105649o0] (by decide +kernel))
private def ws : Array ℕ:=#[47,3,5,11,3,13,7,3,0,167,3,23,5,3,11,29,3,5,13,3,7,229,3,0,31,3,0,5,3,19,61,3]
private def accepted : List ℕ:=[105361,105601,105649]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6577+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6577 {b : ℕ} (lo : 105233≤b) (hi : b<105745) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6577,by omega⟩
  have eq : 16*(6577+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact viaConic105361
  · exact viaConic105601
  · exact viaConic105649
#print axioms conicRange6577
end PrimeQuartic191889.AllSmall
