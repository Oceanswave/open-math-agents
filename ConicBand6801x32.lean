import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve108881a0 : Chart := ⟨108881,27601585,22998796,23249869361785,3913772688,122131192417311055,-4298578042672,-723602231,18405,-415591558975358670938,69887,-1578073745292631971521,221163,13,9⟩
private def box108881a0 := curve108881a0.asBox
private theorem pass108881a0 : window curve108881a0 box108881a0 qs29 0 10=true := by decide +kernel
private theorem no108881a0 {u v:ℤ} : ¬ Parameters curve108881a0 u v := by
  apply misses (b:=box108881a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108881a0
private def shape108881o0 : Shape 108881:=primeShape curve108881a0 (by
  constructor
  · change Nat.Prime 108881;norm_num
  · decide +kernel) no108881a0
theorem viaConic108881 : PowerfulEuclid.Cube.Primitive.SquareGoal 108881:=squareGoal (by decide +kernel) (clearNorm 108881 108881 (by norm_num) (by decide) (by decide) [shape108881o0] (by decide +kernel))
private def curve108929a0 : Chart := ⟨108929,35397308,6287335,83463059287,37415676172,397187851926170,19244032261,8626912139,-48,-4395810592963513,3959,362562794532136416,221090,14,10⟩
private def box108929a0 := curve108929a0.asBox
private theorem pass108929a0 : window curve108929a0 box108929a0 qs29 0 11=true := by decide +kernel
private theorem no108929a0 {u v:ℤ} : ¬ Parameters curve108929a0 u v := by
  apply misses (b:=box108929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108929a0
private def shape108929o0 : Shape 108929:=primeShape curve108929a0 (by
  constructor
  · change Nat.Prime 108929;norm_num
  · decide +kernel) no108929a0
theorem viaConic108929 : PowerfulEuclid.Cube.Primitive.SquareGoal 108929:=squareGoal (by decide +kernel) (clearNorm 108929 108929 (by norm_num) (by decide) (by decide) [shape108929o0] (by decide +kernel))
private def curve108961a0 : Chart := ⟨108961,24351759,26469440,320,9,1529439,71,2,0,1,1,339327,221042,55,2⟩
private def box108961a0 := curve108961a0.asBox
private theorem pass108961a0 : window curve108961a0 box108961a0 qs29 0 3=true := by decide +kernel
private theorem no108961a0 {u v:ℤ} : ¬ Parameters curve108961a0 u v := by
  apply misses (b:=box108961a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤2 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass108961a0
private def shape108961o0 : Shape 108961:=primeShape curve108961a0 (by
  constructor
  · change Nat.Prime 108961;norm_num
  · decide +kernel) no108961a0
theorem viaConic108961 : PowerfulEuclid.Cube.Primitive.SquareGoal 108961:=squareGoal (by decide +kernel) (clearNorm 108961 108961 (by norm_num) (by decide) (by decide) [shape108961o0] (by decide +kernel))
private def curve109073a0 : Chart := ⟨109073,10699364,34397039,143763140,1436149,454870411034,9592291,95824,91,2761874085690,34,1031908999049,220871,15,10⟩
private def box109073a0 := curve109073a0.asBox
private theorem pass109073a0 : window curve109073a0 box109073a0 qs29 0 11=true := by decide +kernel
private theorem no109073a0 {u v:ℤ} : ¬ Parameters curve109073a0 u v := by
  apply misses (b:=box109073a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109073a0
private def shape109073o0 : Shape 109073:=primeShape curve109073a0 (by
  constructor
  · change Nat.Prime 109073;norm_num
  · decide +kernel) no109073a0
theorem viaConic109073 : PowerfulEuclid.Cube.Primitive.SquareGoal 109073:=squareGoal (by decide +kernel) (clearNorm 109073 109073 (by norm_num) (by decide) (by decide) [shape109073o0] (by decide +kernel))
private def curve109121a0 : Chart := ⟨109121,35994080,1942369,3237840621801,4170394408,19424079983922716,1395352132418,1797237545,8989,75245440880044944719,20264,169626611858185644653,220799,21,3⟩
private def box109121a0 := curve109121a0.asBox
private theorem pass109121a0 : window curve109121a0 box109121a0 qs29 0 4=true := by decide +kernel
private theorem no109121a0 {u v:ℤ} : ¬ Parameters curve109121a0 u v := by
  apply misses (b:=box109121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109121a0
private def shape109121o0 : Shape 109121:=primeShape curve109121a0 (by
  constructor
  · change Nat.Prime 109121;norm_num
  · decide +kernel) no109121a0
theorem viaConic109121 : PowerfulEuclid.Cube.Primitive.SquareGoal 109121:=squareGoal (by decide +kernel) (clearNorm 109121 109121 (by norm_num) (by decide) (by decide) [shape109121o0] (by decide +kernel))
private def curve109169a0 : Chart := ⟨109169,33501400,13368553,1790571652015471,2381330013300,10358388500726612960,-781424433409292,-1039237639169,93672,-423445254914456231448971,1218829,-5509729231810271736705930,220726,26,3⟩
private def box109169a0 := curve109169a0.asBox
private theorem pass109169a0 : window curve109169a0 box109169a0 qs29 0 4=true := by decide +kernel
private theorem no109169a0 {u v:ℤ} : ¬ Parameters curve109169a0 u v := by
  apply misses (b:=box109169a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109169a0
private def shape109169o0 : Shape 109169:=primeShape curve109169a0 (by
  constructor
  · change Nat.Prime 109169;norm_num
  · decide +kernel) no109169a0
theorem viaConic109169 : PowerfulEuclid.Cube.Primitive.SquareGoal 109169:=squareGoal (by decide +kernel) (clearNorm 109169 109169 (by norm_num) (by decide) (by decide) [shape109169o0] (by decide +kernel))
private def curve109201a0 : Chart := ⟨109201,20195695,29905524,186923007072165377,10706112824614405,763958110306891516380,32108562260522973,1839034667704658,-2432814,-319254150861460018681668355,-4911527,-644531551453639341591884349,220677,19,7⟩
private def box109201a0 := curve109201a0.asBox
private theorem pass109201a0 : window curve109201a0 box109201a0 qs29 0 8=true := by decide +kernel
private theorem no109201a0 {u v:ℤ} : ¬ Parameters curve109201a0 u v := by
  apply misses (b:=box109201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109201a0
private def shape109201o0 : Shape 109201:=primeShape curve109201a0 (by
  constructor
  · change Nat.Prime 109201;norm_num
  · decide +kernel) no109201a0
theorem viaConic109201 : PowerfulEuclid.Cube.Primitive.SquareGoal 109201:=squareGoal (by decide +kernel) (clearNorm 109201 109201 (by norm_num) (by decide) (by decide) [shape109201o0] (by decide +kernel))
private def curve109297a0 : Chart := ⟨109297,33727913,12964248,70156611559105787,15449013008135552,360353419390195785279,19875898685660853,4376822234130611,727546,74275789011131701750910329,6973855,711966779522155126842969039,220532,33,3⟩
private def box109297a0 := curve109297a0.asBox
private theorem pass109297a0 : window curve109297a0 box109297a0 qs29 0 4=true := by decide +kernel
private theorem no109297a0 {u v:ℤ} : ¬ Parameters curve109297a0 u v := by
  apply misses (b:=box109297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109297a0
private def shape109297o0 : Shape 109297:=primeShape curve109297a0 (by
  constructor
  · change Nat.Prime 109297;norm_num
  · decide +kernel) no109297a0
theorem viaConic109297 : PowerfulEuclid.Cube.Primitive.SquareGoal 109297:=squareGoal (by decide +kernel) (clearNorm 109297 109297 (by norm_num) (by decide) (by decide) [shape109297o0] (by decide +kernel))
private def curve109313a0 : Chart := ⟨109313,32215664,16381951,314556556304377876545,51287532630894762746,1604459608076027473477594,-33950440427533876046,-5535520676210297707,109827180,-19018895482065069499566009590071,167388871,-28986917832269504981088372980688,220508,14,8⟩
private def box109313a0 := curve109313a0.asBox
private theorem pass109313a0 : window curve109313a0 box109313a0 qs29 0 9=true := by decide +kernel
private theorem no109313a0 {u v:ℤ} : ¬ Parameters curve109313a0 u v := by
  apply misses (b:=box109313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass109313a0
private def shape109313o0 : Shape 109313:=primeShape curve109313a0 (by
  constructor
  · change Nat.Prime 109313;norm_num
  · decide +kernel) no109313a0
theorem viaConic109313 : PowerfulEuclid.Cube.Primitive.SquareGoal 109313:=squareGoal (by decide +kernel) (clearNorm 109313 109313 (by norm_num) (by decide) (by decide) [shape109313o0] (by decide +kernel))
private def ws : Array ℕ:=#[37,43,3,5,0,3,7,0,3,0,11,3,67,5,3,13,0,3,5,0,3,11,0,3,0,149,3,7,5,3,0,0]
private def accepted : List ℕ:=[108881,108929,108961,109073,109121,109169,109201,109297,109313]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6801+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6801 {b : ℕ} (lo : 108817≤b) (hi : b<109329) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6801,by omega⟩
  have eq : 16*(6801+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic108881
  · exact viaConic108929
  · exact viaConic108961
  · exact viaConic109073
  · exact viaConic109121
  · exact viaConic109169
  · exact viaConic109201
  · exact viaConic109297
  · exact viaConic109313
#print axioms conicRange6801
end PrimeQuartic191889.AllSmall
