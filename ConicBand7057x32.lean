import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve112913a0 : Chart := ⟨112913,30043816,23171879,15758582011747823512499,2687458018381856640778,72671839027498968376228714,-3180286609753384065507,-542363947705611243055,528382837,-7749326822695945727926474454915775,-1695391153,24864812436942015957446191283735248,215213,17,7⟩
private def box112913a0 := curve112913a0.asBox
private theorem pass112913a0 : window curve112913a0 box112913a0 qs29 0 8=true := by decide +kernel
private theorem no112913a0 {u v:ℤ} : ¬ Parameters curve112913a0 u v := by
  apply misses (b:=box112913a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass112913a0
private def shape112913o0 : Shape 112913:=primeShape curve112913a0 (by
  constructor
  · change Nat.Prime 112913;norm_num
  · decide +kernel) no112913a0
theorem viaConic112913 : PowerfulEuclid.Cube.Primitive.SquareGoal 112913:=squareGoal (by decide +kernel) (clearNorm 112913 112913 (by norm_num) (by decide) (by decide) [shape112913o0] (by decide +kernel))
private def curve113041a0 : Chart := ⟨113041,29912300,23446161,2889,100,15356150,260,9,0,1,1,1381999,215031,16,6⟩
private def box113041a0 := curve113041a0.asBox
private theorem pass113041a0 : window curve113041a0 box113041a0 qs29 0 7=true := by decide +kernel
private theorem no113041a0 {u v:ℤ} : ¬ Parameters curve113041a0 u v := by
  apply misses (b:=box113041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113041a0
private def shape113041o0 : Shape 113041:=primeShape curve113041a0 (by
  constructor
  · change Nat.Prime 113041;norm_num
  · decide +kernel) no113041a0
theorem viaConic113041 : PowerfulEuclid.Cube.Primitive.SquareGoal 113041:=squareGoal (by decide +kernel) (clearNorm 113041 113041 (by norm_num) (by decide) (by decide) [shape113041o0] (by decide +kernel))
private def curve113089a0 : Chart := ⟨113089,35959545,12378212,178814185389351319094903,23406924250985245313040,1013148313390011331888239645,-69143297319117596889191,-9050914608860316282313,3518233491,-1378306493171710408636234116094429646,-2340883067,917066573112730345219776945444682691,214962,13,7⟩
private def box113089a0 := curve113089a0.asBox
private theorem pass113089a0 : window curve113089a0 box113089a0 qs29 0 8=true := by decide +kernel
private theorem no113089a0 {u v:ℤ} : ¬ Parameters curve113089a0 u v := by
  apply misses (b:=box113089a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113089a0
private def shape113089o0 : Shape 113089:=primeShape curve113089a0 (by
  constructor
  · change Nat.Prime 113089;norm_num
  · decide +kernel) no113089a0
theorem viaConic113089 : PowerfulEuclid.Cube.Primitive.SquareGoal 113089:=squareGoal (by decide +kernel) (clearNorm 113089 113089 (by norm_num) (by decide) (by decide) [shape113089o0] (by decide +kernel))
private def curve113153a0 : Chart := ⟨113153,38059801,466324,171055577,17951744,1048093937987,-13781214,-1446295,-2,168880864393,789,-66623501003038,214871,42,1⟩
private def box113153a0 := curve113153a0.asBox
private theorem pass113153a0 : window curve113153a0 box113153a0 qs29 0 2=true := by decide +kernel
private theorem no113153a0 {u v:ℤ} : ¬ Parameters curve113153a0 u v := by
  apply misses (b:=box113153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113153a0
private def shape113153o0 : Shape 113153:=primeShape curve113153a0 (by
  constructor
  · change Nat.Prime 113153;norm_num
  · decide +kernel) no113153a0
theorem viaConic113153 : PowerfulEuclid.Cube.Primitive.SquareGoal 113153:=squareGoal (by decide +kernel) (clearNorm 113153 113153 (by norm_num) (by decide) (by decide) [shape113153o0] (by decide +kernel))
private def curve113233a0 : Chart := ⟨113233,31394609,21592116,19475049015,6320929648,73054281534143,-5360660737,-1739885705,13,-261413968152096,2091,-42047431338925595,214757,19,8⟩
private def box113233a0 := curve113233a0.asBox
private theorem pass113233a0 : window curve113233a0 box113233a0 qs29 0 9=true := by decide +kernel
private theorem no113233a0 {u v:ℤ} : ¬ Parameters curve113233a0 u v := by
  apply misses (b:=box113233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113233a0
private def shape113233o0 : Shape 113233:=primeShape curve113233a0 (by
  constructor
  · change Nat.Prime 113233;norm_num
  · decide +kernel) no113233a0
theorem viaConic113233 : PowerfulEuclid.Cube.Primitive.SquareGoal 113233:=squareGoal (by decide +kernel) (clearNorm 113233 113233 (by norm_num) (by decide) (by decide) [shape113233o0] (by decide +kernel))
private def curve113329a0 : Chart := ⟨113329,25150960,28687383,55242936622912970009,437983046309964040,274521791645166129008400,12320002074669407020,97676777685470089,-81334453,-4979496127165989486920252138262,14454284,884926971832678670439445996619,214621,11,10⟩
private def box113329a0 := curve113329a0.asBox
private theorem pass113329a0 : window curve113329a0 box113329a0 qs29 0 11=true := by decide +kernel
private theorem no113329a0 {u v:ℤ} : ¬ Parameters curve113329a0 u v := by
  apply misses (b:=box113329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass113329a0
private def shape113329o0 : Shape 113329:=primeShape curve113329a0 (by
  constructor
  · change Nat.Prime 113329;norm_num
  · decide +kernel) no113329a0
theorem viaConic113329 : PowerfulEuclid.Cube.Primitive.SquareGoal 113329:=squareGoal (by decide +kernel) (clearNorm 113329 113329 (by norm_num) (by decide) (by decide) [shape113329o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,5,37,3,19,13,3,0,7,3,0,5,3,23,0,3,5,11,3,0,269,3,7,19,3,0,5,3,11,7,3]
private def accepted : List ℕ:=[112913,113041,113089,113153,113233,113329]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7057+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7057 {b : ℕ} (lo : 112913≤b) (hi : b<113425) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7057,by omega⟩
  have eq : 16*(7057+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic112913
  · exact viaConic113041
  · exact viaConic113089
  · exact viaConic113153
  · exact viaConic113233
  · exact viaConic113329
#print axioms conicRange7057
end PrimeQuartic191889.AllSmall
