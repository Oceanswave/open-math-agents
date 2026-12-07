import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve126241a0 : Chart := ⟨126241,40727060,18793161,111401668045733,18684118706,710885415164060268,-19949500462370,-3345899943,112492,-14320611861985964535097,31489,-4008656143744231031946,197937,10,8⟩
private def box126241a0 := curve126241a0.asBox
private theorem pass126241a0 : window curve126241a0 box126241a0 qs29 0 9=true := by decide +kernel
private theorem no126241a0 {u v:ℤ} : ¬ Parameters curve126241a0 u v := by
  apply misses (b:=box126241a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126241a0
private def shape126241o0 : Shape 126241:=primeShape curve126241a0 (by
  constructor
  · change Nat.Prime 126241;norm_num
  · decide +kernel) no126241a0
theorem viaConic126241 : PowerfulEuclid.Cube.Primitive.SquareGoal 126241:=squareGoal (by decide +kernel) (clearNorm 126241 126241 (by norm_num) (by decide) (by decide) [shape126241o0] (by decide +kernel))
private def curve126257a0 : Chart := ⟨126257,32533112,30890743,16152749985924735545385513,114796785220935600269132,91505565139672646280934484908,4428266221482350746370959,31471466268691254815853,-20663848708,-518377296246260940802045909943737697685,45244823313,1135020368642777153819341625055742345913,197918,12,7⟩
private def box126257a0 := curve126257a0.asBox
private theorem pass126257a0 : window curve126257a0 box126257a0 qs29 0 8=true := by decide +kernel
private theorem no126257a0 {u v:ℤ} : ¬ Parameters curve126257a0 u v := by
  apply misses (b:=box126257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126257a0
private def shape126257o0 : Shape 126257:=primeShape curve126257a0 (by
  constructor
  · change Nat.Prime 126257;norm_num
  · decide +kernel) no126257a0
theorem viaConic126257 : PowerfulEuclid.Cube.Primitive.SquareGoal 126257:=squareGoal (by decide +kernel) (clearNorm 126257 126257 (by norm_num) (by decide) (by decide) [shape126257o0] (by decide +kernel))
private def curve126337a0 : Chart := ⟨126337,20522152,39941343,9331092694140646,7191015931449,42207677374600746806,-1704663143168595,-1313700358799,-484571,3736413575308477622948243,-1014820,7825039518449410429679729,197824,16,7⟩
private def box126337a0 := curve126337a0.asBox
private theorem pass126337a0 : window curve126337a0 box126337a0 qs29 0 8=true := by decide +kernel
private theorem no126337a0 {u v:ℤ} : ¬ Parameters curve126337a0 u v := by
  apply misses (b:=box126337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126337a0
private def shape126337o0 : Shape 126337:=primeShape curve126337a0 (by
  constructor
  · change Nat.Prime 126337;norm_num
  · decide +kernel) no126337a0
theorem viaConic126337 : PowerfulEuclid.Cube.Primitive.SquareGoal 126337:=squareGoal (by decide +kernel) (clearNorm 126337 126337 (by norm_num) (by decide) (by decide) [shape126337o0] (by decide +kernel))
private def curve126433a0 : Chart := ⟨126433,36580716,26132759,505580677499560,15112589665617,2990445971014351446,-211490346647353,-6321774089405,-78708,98458886248341762114269,-421363,527099299769528255193306,197712,24,3⟩
private def box126433a0 := curve126433a0.asBox
private theorem pass126433a0 : window curve126433a0 box126433a0 qs29 0 4=true := by decide +kernel
private theorem no126433a0 {u v:ℤ} : ¬ Parameters curve126433a0 u v := by
  apply misses (b:=box126433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126433a0
private def shape126433o0 : Shape 126433:=primeShape curve126433a0 (by
  constructor
  · change Nat.Prime 126433;norm_num
  · decide +kernel) no126433a0
theorem viaConic126433 : PowerfulEuclid.Cube.Primitive.SquareGoal 126433:=squareGoal (by decide +kernel) (clearNorm 126433 126433 (by norm_num) (by decide) (by decide) [shape126433o0] (by decide +kernel))
private def curve126481a0 : Chart := ⟨126481,44602129,5832900,1185834769265339,561758343754311,6393222302873888240,507427029013076,240380342002583,152499,417192237123582940833974,-502855,-1375662806961221383176729,197655,15,7⟩
private def box126481a0 := curve126481a0.asBox
private theorem pass126481a0 : window curve126481a0 box126481a0 qs29 0 8=true := by decide +kernel
private theorem no126481a0 {u v:ℤ} : ¬ Parameters curve126481a0 u v := by
  apply misses (b:=box126481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126481a0
private def shape126481o0 : Shape 126481:=primeShape curve126481a0 (by
  constructor
  · change Nat.Prime 126481;norm_num
  · decide +kernel) no126481a0
theorem viaConic126481 : PowerfulEuclid.Cube.Primitive.SquareGoal 126481:=squareGoal (by decide +kernel) (clearNorm 126481 126481 (by norm_num) (by decide) (by decide) [shape126481o0] (by decide +kernel))
private def curve126641a0 : Chart := ⟨126641,44959255,3118736,116917215890879183,2246307471622345,782758968525390212740,-263447955853252,-5061573756333,-449149,792200035281847815660216,18480210,-32595025290084040755833989,197468,45,1⟩
private def box126641a0 := curve126641a0.asBox
private theorem pass126641a0 : window curve126641a0 box126641a0 qs29 0 2=true := by decide +kernel
private theorem no126641a0 {u v:ℤ} : ¬ Parameters curve126641a0 u v := by
  apply misses (b:=box126641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass126641a0
private def shape126641o0 : Shape 126641:=primeShape curve126641a0 (by
  constructor
  · change Nat.Prime 126641;norm_num
  · decide +kernel) no126641a0
theorem viaConic126641 : PowerfulEuclid.Cube.Primitive.SquareGoal 126641:=squareGoal (by decide +kernel) (clearNorm 126641 126641 (by norm_num) (by decide) (by decide) [shape126641o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,0,3,47,5,3,0,29,3,5,11,3,0,31,3,0,7,3,13,5,3,11,71,3,5,0,3,19,151,3,7]
private def accepted : List ℕ:=[126241,126257,126337,126433,126481,126641]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7889+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7889 {b : ℕ} (lo : 126225≤b) (hi : b<126737) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7889,by omega⟩
  have eq : 16*(7889+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic126241
  · exact viaConic126257
  · exact viaConic126337
  · exact viaConic126433
  · exact viaConic126481
  · exact viaConic126641
#print axioms conicRange7889
end PrimeQuartic191889.AllSmall
