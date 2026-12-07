import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve147761a0 : Chart := ⟨147761,22663316,52081535,3205937884836927993649146,873739449438497078125,15252626744171134839132908816,-395490661877983010132185,-107786178516341587994,13449460325,-25306415283999901643298951241991596394,12851471821,-24181244083698834074639947708482344103,175897,10,9⟩
private def box147761a0 := curve147761a0.asBox
private theorem pass147761a0 : window curve147761a0 box147761a0 qs29 0 10=true := by decide +kernel
private theorem no147761a0 {u v:ℤ} : ¬ Parameters curve147761a0 u v := by
  apply misses (b:=box147761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147761a0
private def shape147761o0 : Shape 147761:=primeShape curve147761a0 (by
  constructor
  · change Nat.Prime 147761;norm_num
  · decide +kernel) no147761a0
theorem viaConic147761 : PowerfulEuclid.Cube.Primitive.SquareGoal 147761:=squareGoal (by decide +kernel) (clearNorm 147761 147761 (by norm_num) (by decide) (by decide) [shape147761o0] (by decide +kernel))
private def curve147793a0 : Chart := ⟨147793,39357071,40978404,11519731938384,83383625,72268740398878751,-3324746167529,-24065611,-20841,434695515339581521865,-22648,472385395682109414481,175868,12,6⟩
private def box147793a0 := curve147793a0.asBox
private theorem pass147793a0 : window curve147793a0 box147793a0 qs29 0 7=true := by decide +kernel
private theorem no147793a0 {u v:ℤ} : ¬ Parameters curve147793a0 u v := by
  apply misses (b:=box147793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147793a0
private def shape147793o0 : Shape 147793:=primeShape curve147793a0 (by
  constructor
  · change Nat.Prime 147793;norm_num
  · decide +kernel) no147793a0
theorem viaConic147793 : PowerfulEuclid.Cube.Primitive.SquareGoal 147793:=squareGoal (by decide +kernel) (clearNorm 147793 147793 (by norm_num) (by decide) (by decide) [shape147793o0] (by decide +kernel))
private def curve147937a0 : Chart := ⟨147937,33822927,45756568,376,9,2114079,167,4,0,1,1,938944,175740,48,1⟩
private def box147937a0 := curve147937a0.asBox
private theorem pass147937a0 : window curve147937a0 box147937a0 qs29 0 2=true := by decide +kernel
private theorem no147937a0 {u v:ℤ} : ¬ Parameters curve147937a0 u v := by
  apply misses (b:=box147937a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass147937a0
private def shape147937o0 : Shape 147937:=primeShape curve147937a0 (by
  constructor
  · change Nat.Prime 147937;norm_num
  · decide +kernel) no147937a0
theorem viaConic147937 : PowerfulEuclid.Cube.Primitive.SquareGoal 147937:=squareGoal (by decide +kernel) (clearNorm 147937 147937 (by norm_num) (by decide) (by decide) [shape147937o0] (by decide +kernel))
private def curve148193a0 : Chart := ⟨148193,44465839,35739056,7923439857283,793094159891,48108892508305376,-3599295763364,-360270349881,17837,-389808173431066554176,-18631,407160177114660591515,175512,11,7⟩
private def box148193a0 := curve148193a0.asBox
private theorem pass148193a0 : window curve148193a0 box148193a0 qs29 0 8=true := by decide +kernel
private theorem no148193a0 {u v:ℤ} : ¬ Parameters curve148193a0 u v := by
  apply misses (b:=box148193a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass148193a0
private def shape148193o0 : Shape 148193:=primeShape curve148193a0 (by
  constructor
  · change Nat.Prime 148193;norm_num
  · decide +kernel) no148193a0
theorem viaConic148193 : PowerfulEuclid.Cube.Primitive.SquareGoal 148193:=squareGoal (by decide +kernel) (clearNorm 148193 148193 (by norm_num) (by decide) (by decide) [shape148193o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,5,0,3,0,79,3,163,199,3,7,5,3,0,13,3,5,7,3,179,11,3,373,23,3,167,5,3,71,0,3,5]
private def accepted : List ℕ:=[147761,147793,147937,148193]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(9233+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange9233 {b : ℕ} (lo : 147729≤b) (hi : b<148241) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-9233,by omega⟩
  have eq : 16*(9233+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic147761
  · exact viaConic147793
  · exact viaConic147937
  · exact viaConic148193
#print axioms conicRange9233
end PrimeQuartic191889.AllSmall
