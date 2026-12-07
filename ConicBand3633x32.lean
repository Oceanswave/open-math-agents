import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve58129a0 : Chart := ⟨58129,13443120,3962233,1691865837689,1081306767384,2874799889308128,409407844754,261661098233,-14140,-9836651105510407389,-3669,-2552381393643400616,354106,28,26⟩
private def box58129a0 := curve58129a0.asBox
private theorem pass58129a0 : window curve58129a0 box58129a0 qs29 0 27=true := by decide +kernel
private theorem no58129a0 {u v:ℤ} : ¬ Parameters curve58129a0 u v := by
  apply misses (b:=box58129a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58129a0
private def shape58129o0 : Shape 58129:=primeShape curve58129a0 (by
  constructor
  · change Nat.Prime 58129;norm_num
  · decide +kernel) no58129a0
theorem viaConic58129 : PowerfulEuclid.Cube.Primitive.SquareGoal 58129:=squareGoal (by decide +kernel) (clearNorm 58129 58129 (by norm_num) (by decide) (by decide) [shape58129o0] (by decide +kernel))
private def curve58193a0 : Chart := ⟨58193,12946516,5427151,382258973,35180750,1315209388108,-135927904,-12509963,-150,70151520856507,343,-160413144358546,353814,18,16⟩
private def box58193a0 := curve58193a0.asBox
private theorem pass58193a0 : window curve58193a0 box58193a0 qs29 0 17=true := by decide +kernel
private theorem no58193a0 {u v:ℤ} : ¬ Parameters curve58193a0 u v := by
  apply misses (b:=box58193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58193a0
private def shape58193o0 : Shape 58193:=primeShape curve58193a0 (by
  constructor
  · change Nat.Prime 58193;norm_num
  · decide +kernel) no58193a0
theorem viaConic58193 : PowerfulEuclid.Cube.Primitive.SquareGoal 58193:=squareGoal (by decide +kernel) (clearNorm 58193 58193 (by norm_num) (by decide) (by decide) [shape58193o0] (by decide +kernel))
private def curve58321a0 : Chart := ⟨58321,11475919,8165340,4894651439279843971,5517961684923119,16567866680505711584040,-610620243916318204,-688379785929025,21879776,-45222950213160561599118958373,-16446739,33993495132941311726140712698,353231,22,13⟩
private def box58321a0 := curve58321a0.asBox
private theorem pass58321a0 : window curve58321a0 box58321a0 qs29 0 14=true := by decide +kernel
private theorem no58321a0 {u v:ℤ} : ¬ Parameters curve58321a0 u v := by
  apply misses (b:=box58321a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58321a0
private def shape58321o0 : Shape 58321:=primeShape curve58321a0 (by
  constructor
  · change Nat.Prime 58321;norm_num
  · decide +kernel) no58321a0
theorem viaConic58321 : PowerfulEuclid.Cube.Primitive.SquareGoal 58321:=squareGoal (by decide +kernel) (clearNorm 58321 58321 (by norm_num) (by decide) (by decide) [shape58321o0] (by decide +kernel))
private def curve58337a0 : Chart := ⟨58337,13812433,2783792,18292845209586497,3929268341289168,63313451738219736329,-3310127053377699,-711008992175023,-777359,8905965869105135558521287,-2381939,27289151391172440901988188,353159,20,13⟩
private def box58337a0 := curve58337a0.asBox
private theorem pass58337a0 : window curve58337a0 box58337a0 qs29 0 14=true := by decide +kernel
private theorem no58337a0 {u v:ℤ} : ¬ Parameters curve58337a0 u v := by
  apply misses (b:=box58337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58337a0
private def shape58337o0 : Shape 58337:=primeShape curve58337a0 (by
  constructor
  · change Nat.Prime 58337;norm_num
  · decide +kernel) no58337a0
theorem viaConic58337 : PowerfulEuclid.Cube.Primitive.SquareGoal 58337:=squareGoal (by decide +kernel) (clearNorm 58337 58337 (by norm_num) (by decide) (by decide) [shape58337o0] (by decide +kernel))
private def curve58369a0 : Chart := ⟨58369,12683528,6163425,178010114730218557387272229,9550459176235293548828596,616276790528537789737819710120,14123465527668417785756902,757741104506270169837317,145530369974,7115837793996665223045149688921670653065,166921602907,8161781288760143565574132701040237415771,353013,20,13⟩
private def box58369a0 := curve58369a0.asBox
private theorem pass58369a0 : window curve58369a0 box58369a0 qs29 0 14=true := by decide +kernel
private theorem no58369a0 {u v:ℤ} : ¬ Parameters curve58369a0 u v := by
  apply misses (b:=box58369a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58369a0
private def shape58369o0 : Shape 58369:=primeShape curve58369a0 (by
  constructor
  · change Nat.Prime 58369;norm_num
  · decide +kernel) no58369a0
theorem viaConic58369 : PowerfulEuclid.Cube.Primitive.SquareGoal 58369:=squareGoal (by decide +kernel) (clearNorm 58369 58369 (by norm_num) (by decide) (by decide) [shape58369o0] (by decide +kernel))
private def curve58417a0 : Chart := ⟨58417,6122412,12722687,239,4,570346,-60,-1,0,1,1,-143206,352796,98,3⟩
private def box58417a0 := curve58417a0.asBox
private theorem pass58417a0 : window curve58417a0 box58417a0 qs29 0 4=true := by decide +kernel
private theorem no58417a0 {u v:ℤ} : ¬ Parameters curve58417a0 u v := by
  apply misses (b:=box58417a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58417a0
private def shape58417o0 : Shape 58417:=primeShape curve58417a0 (by
  constructor
  · change Nat.Prime 58417;norm_num
  · decide +kernel) no58417a0
theorem viaConic58417 : PowerfulEuclid.Cube.Primitive.SquareGoal 58417:=squareGoal (by decide +kernel) (clearNorm 58417 58417 (by norm_num) (by decide) (by decide) [shape58417o0] (by decide +kernel))
private def curve58481a0 : Chart := ⟨58481,13708321,3476860,2584706537848374094025,484903206771237177077,8924276562078852352473304,17955878375544620037,3368607954984275834,-761981613,-47240330350130726790623005886474,353337818,21905771691520287404825968891887,352506,17,16⟩
private def box58481a0 := curve58481a0.asBox
private theorem pass58481a0 : window curve58481a0 box58481a0 qs29 0 17=true := by decide +kernel
private theorem no58481a0 {u v:ℤ} : ¬ Parameters curve58481a0 u v := by
  apply misses (b:=box58481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass58481a0
private def shape58481o0 : Shape 58481:=primeShape curve58481a0 (by
  constructor
  · change Nat.Prime 58481;norm_num
  · decide +kernel) no58481a0
theorem viaConic58481 : PowerfulEuclid.Cube.Primitive.SquareGoal 58481:=squareGoal (by decide +kernel) (clearNorm 58481 58481 (by norm_num) (by decide) (by decide) [shape58481o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,5,3,7,0,3,5,139,3,19,7,3,0,0,3,0,5,3,0,71,3,5,0,3,7,107,3,157,19,3,29,5]
private def accepted : List ℕ:=[58129,58193,58321,58337,58369,58417,58481]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3633+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3633 {b : ℕ} (lo : 58129≤b) (hi : b<58641) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3633,by omega⟩
  have eq : 16*(3633+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic58129
  · exact viaConic58193
  · exact viaConic58321
  · exact viaConic58337
  · exact viaConic58369
  · exact viaConic58417
  · exact viaConic58481
#print axioms conicRange3633
end PrimeQuartic191889.AllSmall
