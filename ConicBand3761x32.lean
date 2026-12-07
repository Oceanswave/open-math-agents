import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve60209a0 : Chart := ⟨60209,10172225,10714052,22227759,103600,70543396175,6659531,31039,-51,-1077890156057,-32,-676323235173,344891,19,15⟩
private def box60209a0 := curve60209a0.asBox
private theorem pass60209a0 : window curve60209a0 box60209a0 qs29 0 16=true := by decide +kernel
private theorem no60209a0 {u v:ℤ} : ¬ Parameters curve60209a0 u v := by
  apply misses (b:=box60209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤15 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60209a0
private def shape60209o0 : Shape 60209:=primeShape curve60209a0 (by
  constructor
  · change Nat.Prime 60209;norm_num
  · decide +kernel) no60209a0
theorem viaConic60209 : PowerfulEuclid.Cube.Primitive.SquareGoal 60209:=squareGoal (by decide +kernel) (clearNorm 60209 60209 (by norm_num) (by decide) (by decide) [shape60209o0] (by decide +kernel))
private def curve60257a0 : Chart := ⟨60257,9420712,11403407,497001166650165062250949,5950978675412253660284,1503071364585422858702486104,174846683282988421937711,2093574328399976813825,-7915546532,-4185626747160490825173483925466397435,2202271949,1164529617379004291014308284993233088,344685,23,14⟩
private def box60257a0 := curve60257a0.asBox
private theorem pass60257a0 : window curve60257a0 box60257a0 qs29 0 15=true := by decide +kernel
private theorem no60257a0 {u v:ℤ} : ¬ Parameters curve60257a0 u v := by
  apply misses (b:=box60257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60257a0
private def shape60257o0 : Shape 60257:=primeShape curve60257a0 (by
  constructor
  · change Nat.Prime 60257;norm_num
  · decide +kernel) no60257a0
theorem viaConic60257 : PowerfulEuclid.Cube.Primitive.SquareGoal 60257:=squareGoal (by decide +kernel) (clearNorm 60257 60257 (by norm_num) (by decide) (by decide) [shape60257o0] (by decide +kernel))
private def curve60289a0 : Chart := ⟨60289,11574937,9228060,1653875647216389922481,6259098481468796051,5609765778657198329771820,-775721462828091967126,-2935720734628365425,24573557,-64657023650961544389830167333912,714810508,-1880782660878595485128955972701821,344548,20,14⟩
private def box60289a0 := curve60289a0.asBox
private theorem pass60289a0 : window curve60289a0 box60289a0 qs29 0 15=true := by decide +kernel
private theorem no60289a0 {u v:ℤ} : ¬ Parameters curve60289a0 u v := by
  apply misses (b:=box60289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60289a0
private def shape60289o0 : Shape 60289:=primeShape curve60289a0 (by
  constructor
  · change Nat.Prime 60289;norm_num
  · decide +kernel) no60289a0
theorem viaConic60289 : PowerfulEuclid.Cube.Primitive.SquareGoal 60289:=squareGoal (by decide +kernel) (clearNorm 60289 60289 (by norm_num) (by decide) (by decide) [shape60289o0] (by decide +kernel))
private def curve60337a0 : Chart := ⟨60337,14121648,4498793,184635583,14121648,674637020316,3961710,303007,-4,-57902516651,-931,-13476810750520,344342,68,3⟩
private def box60337a0 := curve60337a0.asBox
private theorem pass60337a0 : window curve60337a0 box60337a0 qs29 0 4=true := by decide +kernel
private theorem no60337a0 {u v:ℤ} : ¬ Parameters curve60337a0 u v := by
  apply misses (b:=box60337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60337a0
private def shape60337o0 : Shape 60337:=primeShape curve60337a0 (by
  constructor
  · change Nat.Prime 60337;norm_num
  · decide +kernel) no60337a0
theorem viaConic60337 : PowerfulEuclid.Cube.Primitive.SquareGoal 60337:=squareGoal (by decide +kernel) (clearNorm 60337 60337 (by norm_num) (by decide) (by decide) [shape60337o0] (by decide +kernel))
private def curve60353a0 : Chart := ⟨60353,13473736,6188159,815704757572069835,43280892450396172,2915973023293173182204,-684625833710828,-36325909347149,3456985,-8460602366643853728690187,2795397,-6841436243984029083614584,344274,65,3⟩
private def box60353a0 := curve60353a0.asBox
private theorem pass60353a0 : window curve60353a0 box60353a0 qs29 0 4=true := by decide +kernel
private theorem no60353a0 {u v:ℤ} : ¬ Parameters curve60353a0 u v := by
  apply misses (b:=box60353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60353a0
private def shape60353o0 : Shape 60353:=primeShape curve60353a0 (by
  constructor
  · change Nat.Prime 60353;norm_num
  · decide +kernel) no60353a0
theorem viaConic60353 : PowerfulEuclid.Cube.Primitive.SquareGoal 60353:=squareGoal (by decide +kernel) (clearNorm 60353 60353 (by norm_num) (by decide) (by decide) [shape60353o0] (by decide +kernel))
private def curve60449a0 : Chart := ⟨60449,14235793,4269400,123916007,185193,467329304060,-19965818,-29839,40,-3011914943621,259,-19502149259946,343863,22,10⟩
private def box60449a0 := curve60449a0.asBox
private theorem pass60449a0 : window curve60449a0 box60449a0 qs29 0 11=true := by decide +kernel
private theorem no60449a0 {u v:ℤ} : ¬ Parameters curve60449a0 u v := by
  apply misses (b:=box60449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60449a0
private def shape60449o0 : Shape 60449:=primeShape curve60449a0 (by
  constructor
  · change Nat.Prime 60449;norm_num
  · decide +kernel) no60449a0
theorem viaConic60449 : PowerfulEuclid.Cube.Primitive.SquareGoal 60449:=squareGoal (by decide +kernel) (clearNorm 60449 60449 (by norm_num) (by decide) (by decide) [shape60449o0] (by decide +kernel))
private def curve60497a0 : Chart := ⟨60497,13823332,5507057,402114835263178169,3578480349184,1495047274225713671546,183905451845518070,1636602253449,-6740479,-4608824741504776329968769311,7893754,5397380325426767767364350905,343659,21,11⟩
private def box60497a0 := curve60497a0.asBox
private theorem pass60497a0 : window curve60497a0 box60497a0 qs29 0 12=true := by decide +kernel
private theorem no60497a0 {u v:ℤ} : ¬ Parameters curve60497a0 u v := by
  apply misses (b:=box60497a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60497a0
private def shape60497o0 : Shape 60497:=primeShape curve60497a0 (by
  constructor
  · change Nat.Prime 60497;norm_num
  · decide +kernel) no60497a0
theorem viaConic60497 : PowerfulEuclid.Cube.Primitive.SquareGoal 60497:=squareGoal (by decide +kernel) (clearNorm 60497 60497 (by norm_num) (by decide) (by decide) [shape60497o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,7,0,3,107,0,3,0,5,3,0,0,3,5,11,3,223,0,3,31,0,3,7,5,3,11,13,3,5,7,3,43]
private def accepted : List ℕ:=[60209,60257,60289,60337,60353,60449,60497]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3761+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3761 {b : ℕ} (lo : 60177≤b) (hi : b<60689) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3761,by omega⟩
  have eq : 16*(3761+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic60209
  · exact viaConic60257
  · exact viaConic60289
  · exact viaConic60337
  · exact viaConic60353
  · exact viaConic60449
  · exact viaConic60497
#print axioms conicRange3761
end PrimeQuartic191889.AllSmall
