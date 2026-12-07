import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve131009a0 : Chart := ⟨131009,37209377,29394160,11046605814685834918681019391,340503552014046465140372311,65689620266351840028381902977300,2950324317184397115114379661,90941591150030020033628692,977633027511,17151950638357118950281153546694594244260772,559884285439,9822814242978840536055971345283880289134219,192509,10,8⟩
private def box131009a0 := curve131009a0.asBox
private theorem pass131009a0 : window curve131009a0 box131009a0 qs29 0 9=true := by decide +kernel
private theorem no131009a0 {u v:ℤ} : ¬ Parameters curve131009a0 u v := by
  apply misses (b:=box131009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131009a0
private def shape131009o0 : Shape 131009:=primeShape curve131009a0 (by
  constructor
  · change Nat.Prime 131009;norm_num
  · decide +kernel) no131009a0
theorem viaConic131009 : PowerfulEuclid.Cube.Primitive.SquareGoal 131009:=squareGoal (by decide +kernel) (clearNorm 131009 131009 (by norm_num) (by decide) (by decide) [shape131009o0] (by decide +kernel))
private def curve131041a0 : Chart := ⟨131041,39053520,26926289,107463501,2053790,662537117970,7124554,136161,-103,-4524224385916,8,351396068809,192474,10,9⟩
private def box131041a0 := curve131041a0.asBox
private theorem pass131041a0 : window curve131041a0 box131041a0 qs29 0 10=true := by decide +kernel
private theorem no131041a0 {u v:ℤ} : ¬ Parameters curve131041a0 u v := by
  apply misses (b:=box131041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131041a0
private def shape131041o0 : Shape 131041:=primeShape curve131041a0 (by
  constructor
  · change Nat.Prime 131041;norm_num
  · decide +kernel) no131041a0
theorem viaConic131041 : PowerfulEuclid.Cube.Primitive.SquareGoal 131041:=squareGoal (by decide +kernel) (clearNorm 131041 131041 (by norm_num) (by decide) (by decide) [shape131041o0] (by decide +kernel))
private def curve131249a0 : Chart := ⟨131249,44898815,15653468,269019694123386651,4813389940491815,1791038636176669687240,89229442479096067,1596522894816706,978023,581002669133110386778386014,9564694,5681985744140420130975353379,192245,13,5⟩
private def box131249a0 := curve131249a0.asBox
private theorem pass131249a0 : window curve131249a0 box131249a0 qs29 0 6=true := by decide +kernel
private theorem no131249a0 {u v:ℤ} : ¬ Parameters curve131249a0 u v := by
  apply misses (b:=box131249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131249a0
private def shape131249o0 : Shape 131249:=primeShape curve131249a0 (by
  constructor
  · change Nat.Prime 131249;norm_num
  · decide +kernel) no131249a0
theorem viaConic131249 : PowerfulEuclid.Cube.Primitive.SquareGoal 131249:=squareGoal (by decide +kernel) (clearNorm 131249 131249 (by norm_num) (by decide) (by decide) [shape131249o0] (by decide +kernel))
private def curve131297a0 : Chart := ⟨131297,45805903,12854392,1166700884541487460883147472,598370750580745312510257333,5291699260216148760502011171149,-338788839555580161533857069,-173756045700540909545883233,-63889586560,98173618850378718870540355702170123071239,873984667319,-1342976879806100154692042511913933406720704,192192,44,2⟩
private def box131297a0 := curve131297a0.asBox
private theorem pass131297a0 : window curve131297a0 box131297a0 qs29 0 3=true := by decide +kernel
private theorem no131297a0 {u v:ℤ} : ¬ Parameters curve131297a0 u v := by
  apply misses (b:=box131297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass131297a0
private def shape131297o0 : Shape 131297:=primeShape curve131297a0 (by
  constructor
  · change Nat.Prime 131297;norm_num
  · decide +kernel) no131297a0
theorem viaConic131297 : PowerfulEuclid.Cube.Primitive.SquareGoal 131297:=squareGoal (by decide +kernel) (clearNorm 131297 131297 (by norm_num) (by decide) (by decide) [shape131297o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,43,5,3,13,31,3,5,173,3,29,0,3,0,83,3,7,5,3,71,11,3,5,7,3,19,0,3,53,0,3,11]
private def accepted : List ℕ:=[131009,131041,131249,131297]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8177+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8177 {b : ℕ} (lo : 130833≤b) (hi : b<131345) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8177,by omega⟩
  have eq : 16*(8177+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact viaConic131009
  · exact viaConic131041
  · exact viaConic131249
  · exact viaConic131297
#print axioms conicRange8177
end PrimeQuartic191889.AllSmall
