import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve128833a0 : Chart := ⟨128833,13477959,44234684,2806001007649504,884621775375,10290821434942239813,689247717612625,217292701594,308534,779902991300684549982467,-145693,-368278395611409550132548,194943,17,7⟩
private def box128833a0 := curve128833a0.asBox
private theorem pass128833a0 : window curve128833a0 box128833a0 qs29 0 8=true := by decide +kernel
private theorem no128833a0 {u v:ℤ} : ¬ Parameters curve128833a0 u v := by
  apply misses (b:=box128833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128833a0
private def shape128833o0 : Shape 128833:=primeShape curve128833a0 (by
  constructor
  · change Nat.Prime 128833;norm_num
  · decide +kernel) no128833a0
theorem viaConic128833 : PowerfulEuclid.Cube.Primitive.SquareGoal 128833:=squareGoal (by decide +kernel) (clearNorm 128833 128833 (by norm_num) (by decide) (by decide) [shape128833o0] (by decide +kernel))
private def curve128993a0 : Chart := ⟨128993,42730711,17900444,2807100508399737628,252988722272730411,17565608092585110785017,-1369267221408131927,-123404617596487457,-5989227,51317348830924791211568498005,-29255729,250671155125027405217272553298,194761,22,3⟩
private def box128993a0 := curve128993a0.asBox
private theorem pass128993a0 : window curve128993a0 box128993a0 qs29 0 4=true := by decide +kernel
private theorem no128993a0 {u v:ℤ} : ¬ Parameters curve128993a0 u v := by
  apply misses (b:=box128993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass128993a0
private def shape128993o0 : Shape 128993:=primeShape curve128993a0 (by
  constructor
  · change Nat.Prime 128993;norm_num
  · decide +kernel) no128993a0
theorem viaConic128993 : PowerfulEuclid.Cube.Primitive.SquareGoal 128993:=squareGoal (by decide +kernel) (clearNorm 128993 128993 (by norm_num) (by decide) (by decide) [shape128993o0] (by decide +kernel))
private def curve129089a0 : Chart := ⟨129089,46317895,2405788,248257844489,19880486829,1677083380064488,109804496772,8793143501,-1582,-1173486992160305513,-11721,-8694336937491113096,194653,19,3⟩
private def box129089a0 := curve129089a0.asBox
private theorem pass129089a0 : window curve129089a0 box129089a0 qs29 0 4=true := by decide +kernel
private theorem no129089a0 {u v:ℤ} : ¬ Parameters curve129089a0 u v := by
  apply misses (b:=box129089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129089a0
private def shape129089o0 : Shape 129089:=primeShape curve129089a0 (by
  constructor
  · change Nat.Prime 129089;norm_num
  · decide +kernel) no129089a0
theorem viaConic129089 : PowerfulEuclid.Cube.Primitive.SquareGoal 129089:=squareGoal (by decide +kernel) (clearNorm 129089 129089 (by norm_num) (by decide) (by decide) [shape129089o0] (by decide +kernel))
private def curve129121a0 : Chart := ⟨129121,46397340,148969,5176654631919,2106629620,35261040972096510,422988265571,172134259,-9881,-28469193007477018212,-37453,-107909795132986212235,194616,12,4⟩
private def box129121a0 := curve129121a0.asBox
private theorem pass129121a0 : window curve129121a0 box129121a0 qs29 0 5=true := by decide +kernel
private theorem no129121a0 {u v:ℤ} : ¬ Parameters curve129121a0 u v := by
  apply misses (b:=box129121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129121a0
private def shape129121o0 : Shape 129121:=primeShape curve129121a0 (by
  constructor
  · change Nat.Prime 129121;norm_num
  · decide +kernel) no129121a0
theorem viaConic129121 : PowerfulEuclid.Cube.Primitive.SquareGoal 129121:=squareGoal (by decide +kernel) (clearNorm 129121 129121 (by norm_num) (by decide) (by decide) [shape129121o0] (by decide +kernel))
private def curve129169a0 : Chart := ⟨129169,16050528,43560505,138371289505614,15365194032721,343941529388852070,-24789295334725,-2752683263366,56349,-3472074415835143552460,50782,-3129050790341270650429,194562,16,11⟩
private def box129169a0 := curve129169a0.asBox
private theorem pass129169a0 : window curve129169a0 box129169a0 qs29 0 12=true := by decide +kernel
private theorem no129169a0 {u v:ℤ} : ¬ Parameters curve129169a0 u v := by
  apply misses (b:=box129169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129169a0
private def shape129169o0 : Shape 129169:=primeShape curve129169a0 (by
  constructor
  · change Nat.Prime 129169;norm_num
  · decide +kernel) no129169a0
theorem viaConic129169 : PowerfulEuclid.Cube.Primitive.SquareGoal 129169:=squareGoal (by decide +kernel) (clearNorm 129169 129169 (by norm_num) (by decide) (by decide) [shape129169o0] (by decide +kernel))
private def curve129281a0 : Chart := ⟨129281,45837479,7724860,72033235967867946841559408391,35521055821991976867008225125,374799338905736160103529970189568,27792426273579529319902632539,13705011469049996302500453336,-1958629942073,-283233580608385780969345699234603271408959219,1298999414227,187845721846927722535751096877748814552177544,194436,13,8⟩
private def box129281a0 := curve129281a0.asBox
private theorem pass129281a0 : window curve129281a0 box129281a0 qs29 0 9=true := by decide +kernel
private theorem no129281a0 {u v:ℤ} : ¬ Parameters curve129281a0 u v := by
  apply misses (b:=box129281a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass129281a0
private def shape129281o0 : Shape 129281:=primeShape curve129281a0 (by
  constructor
  · change Nat.Prime 129281;norm_num
  · decide +kernel) no129281a0
theorem viaConic129281 : PowerfulEuclid.Cube.Primitive.SquareGoal 129281:=squareGoal (by decide +kernel) (clearNorm 129281 129281 (by norm_num) (by decide) (by decide) [shape129281o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,19,3,0,7,3,359,157,3,31,5,3,101,0,3,5,11,3,7,0,3,0,29,3,0,5,3,11,13,3,5,0]
private def accepted : List ℕ:=[128833,128993,129089,129121,129169,129281]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(8049+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange8049 {b : ℕ} (lo : 128785≤b) (hi : b<129297) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-8049,by omega⟩
  have eq : 16*(8049+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic128833
  · exact viaConic128993
  · exact viaConic129089
  · exact viaConic129121
  · exact viaConic129169
  · exact viaConic129281
#print axioms conicRange8049
end PrimeQuartic191889.AllSmall
