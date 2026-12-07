import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve106801a0 : Chart := ⟨106801,34633025,4332924,39778590167651117,8150559437619200,222914200144762095795,10606907454242122,2173335688639653,1343188,79838787160468399138016839,-963889,-57293341451320831318284494,224386,18,5⟩
private def box106801a0 := curve106801a0.asBox
private theorem pass106801a0 : window curve106801a0 box106801a0 qs29 0 6=true := by decide +kernel
private theorem no106801a0 {u v:ℤ} : ¬ Parameters curve106801a0 u v := by
  apply misses (b:=box106801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106801a0
private def shape106801o0 : Shape 106801:=primeShape curve106801a0 (by
  constructor
  · change Nat.Prime 106801;norm_num
  · decide +kernel) no106801a0
theorem viaConic106801 : PowerfulEuclid.Cube.Primitive.SquareGoal 106801:=squareGoal (by decide +kernel) (clearNorm 106801 106801 (by norm_num) (by decide) (by decide) [shape106801o0] (by decide +kernel))
private def curve106961a0 : Chart := ⟨106961,34921991,2039240,524808760,34921991,3082373417773,186549049,12413406,13,14243626167234,-458,-501813906507167,224134,14,6⟩
private def box106961a0 := curve106961a0.asBox
private theorem pass106961a0 : window curve106961a0 box106961a0 qs29 0 7=true := by decide +kernel
private theorem no106961a0 {u v:ℤ} : ¬ Parameters curve106961a0 u v := by
  apply misses (b:=box106961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106961a0
private def shape106961o0 : Shape 106961:=primeShape curve106961a0 (by
  constructor
  · change Nat.Prime 106961;norm_num
  · decide +kernel) no106961a0
theorem viaConic106961 : PowerfulEuclid.Cube.Primitive.SquareGoal 106961:=squareGoal (by decide +kernel) (clearNorm 106961 106961 (by norm_num) (by decide) (by decide) [shape106961o0] (by decide +kernel))
private def curve106993a0 : Chart := ⟨106993,34902999,2565784,1692844108973017,1312191336029625,5340949080355491156,-167165781645706,-129576899132897,220706,-116402683952388390814275,336419,-177430946746253160536404,224084,20,12⟩
private def box106993a0 := curve106993a0.asBox
private theorem pass106993a0 : window curve106993a0 box106993a0 qs29 0 13=true := by decide +kernel
private theorem no106993a0 {u v:ℤ} : ¬ Parameters curve106993a0 u v := by
  apply misses (b:=box106993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass106993a0
private def shape106993o0 : Shape 106993:=primeShape curve106993a0 (by
  constructor
  · change Nat.Prime 106993;norm_num
  · decide +kernel) no106993a0
theorem viaConic106993 : PowerfulEuclid.Cube.Primitive.SquareGoal 106993:=squareGoal (by decide +kernel) (clearNorm 106993 106993 (by norm_num) (by decide) (by decide) [shape106993o0] (by decide +kernel))
private def curve107057a0 : Chart := ⟨107057,31775447,14741872,2736,121,15087589,407,18,0,1,1,2244388,223984,15,6⟩
private def box107057a0 := curve107057a0.asBox
private theorem pass107057a0 : window curve107057a0 box107057a0 qs29 0 7=true := by decide +kernel
private theorem no107057a0 {u v:ℤ} : ¬ Parameters curve107057a0 u v := by
  apply misses (b:=box107057a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107057a0
private def shape107057o0 : Shape 107057:=primeShape curve107057a0 (by
  constructor
  · change Nat.Prime 107057;norm_num
  · decide +kernel) no107057a0
theorem viaConic107057 : PowerfulEuclid.Cube.Primitive.SquareGoal 107057:=squareGoal (by decide +kernel) (clearNorm 107057 107057 (by norm_num) (by decide) (by decide) [shape107057o0] (by decide +kernel))
private def curve107089a0 : Chart := ⟨107089,33371712,10697255,39254135713,1699771392,223378865298600,-4996730676,-216367007,-434,12340487941383109,5577,-158578113477174191,223933,25,3⟩
private def box107089a0 := curve107089a0.asBox
private theorem pass107089a0 : window curve107089a0 box107089a0 qs29 0 4=true := by decide +kernel
private theorem no107089a0 {u v:ℤ} : ¬ Parameters curve107089a0 u v := by
  apply misses (b:=box107089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107089a0
private def shape107089o0 : Shape 107089:=primeShape curve107089a0 (by
  constructor
  · change Nat.Prime 107089;norm_num
  · decide +kernel) no107089a0
theorem viaConic107089 : PowerfulEuclid.Cube.Primitive.SquareGoal 107089:=squareGoal (by decide +kernel) (clearNorm 107089 107089 (by norm_num) (by decide) (by decide) [shape107089o0] (by decide +kernel))
private def curve107137a0 : Chart := ⟨107137,19521728,29131713,2889,64,12332152,-316,-7,0,1,1,-1348898,223858,20,7⟩
private def box107137a0 := curve107137a0.asBox
private theorem pass107137a0 : window curve107137a0 box107137a0 qs29 0 8=true := by decide +kernel
private theorem no107137a0 {u v:ℤ} : ¬ Parameters curve107137a0 u v := by
  apply misses (b:=box107137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107137a0
private def shape107137o0 : Shape 107137:=primeShape curve107137a0 (by
  constructor
  · change Nat.Prime 107137;norm_num
  · decide +kernel) no107137a0
theorem viaConic107137 : PowerfulEuclid.Cube.Primitive.SquareGoal 107137:=squareGoal (by decide +kernel) (clearNorm 107137 107137 (by norm_num) (by decide) (by decide) [shape107137o0] (by decide +kernel))
private def curve107201a0 : Chart := ⟨107201,32476601,13312780,78142558250740207,1826902817523547,440909426998307564180,-15094085249210227,-352886154318624,859599,-73208997433378732410092990,4695709,-399916877670743467810764489,223758,16,6⟩
private def box107201a0 := curve107201a0.asBox
private theorem pass107201a0 : window curve107201a0 box107201a0 qs29 0 7=true := by decide +kernel
private theorem no107201a0 {u v:ℤ} : ¬ Parameters curve107201a0 u v := by
  apply misses (b:=box107201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass107201a0
private def shape107201o0 : Shape 107201:=primeShape curve107201a0 (by
  constructor
  · change Nat.Prime 107201;norm_num
  · decide +kernel) no107201a0
theorem viaConic107201 : PowerfulEuclid.Cube.Primitive.SquareGoal 107201:=squareGoal (by decide +kernel) (clearNorm 107201 107201 (by norm_num) (by decide) (by decide) [shape107201o0] (by decide +kernel))
private def ws : Array ℕ:=#[13,3,0,223,3,59,5,3,7,19,3,5,0,3,0,7,3,11,0,3,0,5,3,0,83,3,5,0,3,7,23,3]
private def accepted : List ℕ:=[106801,106961,106993,107057,107089,107137,107201]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6673+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6673 {b : ℕ} (lo : 106769≤b) (hi : b<107281) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6673,by omega⟩
  have eq : 16*(6673+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic106801
  · exact viaConic106961
  · exact viaConic106993
  · exact viaConic107057
  · exact viaConic107089
  · exact viaConic107137
  · exact viaConic107201
#print axioms conicRange6673
end PrimeQuartic191889.AllSmall
