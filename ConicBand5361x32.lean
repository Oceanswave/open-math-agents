import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve85793a0 : Chart := ⟨85793,24433684,5871049,5249610748418884772,1198001491386161,25947633291239848509926,-477955291654346189,-109073068396599,-14971045,35367962329138745087432359189,27448069,-64843988539183536335189322312,264447,14,9⟩
private def box85793a0 := curve85793a0.asBox
private theorem pass85793a0 : window curve85793a0 box85793a0 qs29 0 10=true := by decide +kernel
private theorem no85793a0 {u v:ℤ} : ¬ Parameters curve85793a0 u v := by
  apply misses (b:=box85793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85793a0
private def shape85793o0 : Shape 85793:=primeShape curve85793a0 (by
  constructor
  · change Nat.Prime 85793;norm_num
  · decide +kernel) no85793a0
theorem viaConic85793 : PowerfulEuclid.Cube.Primitive.SquareGoal 85793:=squareGoal (by decide +kernel) (clearNorm 85793 85793 (by norm_num) (by decide) (by decide) [shape85793o0] (by decide +kernel))
private def curve85889a0 : Chart := ⟨85889,24349588,6379175,750228555428,264887076447,3075887777249830,-225539126475,-79632265933,8306,-7680521633864626995,-3209,2967348172775293526,264225,14,14⟩
private def box85889a0 := curve85889a0.asBox
private theorem pass85889a0 : window curve85889a0 box85889a0 qs29 0 15=true := by decide +kernel
private theorem no85889a0 {u v:ℤ} : ¬ Parameters curve85889a0 u v := by
  apply misses (b:=box85889a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass85889a0
private def shape85889o0 : Shape 85889:=primeShape curve85889a0 (by
  constructor
  · change Nat.Prime 85889;norm_num
  · decide +kernel) no85889a0
theorem viaConic85889 : PowerfulEuclid.Cube.Primitive.SquareGoal 85889:=squareGoal (by decide +kernel) (clearNorm 85889 85889 (by norm_num) (by decide) (by decide) [shape85889o0] (by decide +kernel))
private def curve86017a0 : Chart := ⟨86017,19305468,16239833,6750843548354687,1050559858421892,25063262117666371326,2316015519262581,360416134456619,202009,1736967676968618249327679,-989517,-8508329058660536036612116,263930,15,13⟩
private def box86017a0 := curve86017a0.asBox
private theorem pass86017a0 : window curve86017a0 box86017a0 qs29 0 14=true := by decide +kernel
private theorem no86017a0 {u v:ℤ} : ¬ Parameters curve86017a0 u v := by
  apply misses (b:=box86017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86017a0
private def shape86017o0 : Shape 86017:=primeShape curve86017a0 (by
  constructor
  · change Nat.Prime 86017;norm_num
  · decide +kernel) no86017a0
theorem viaConic86017 : PowerfulEuclid.Cube.Primitive.SquareGoal 86017:=squareGoal (by decide +kernel) (clearNorm 86017 86017 (by norm_num) (by decide) (by decide) [shape86017o0] (by decide +kernel))
private def curve86113a0 : Chart := ⟨86113,17738864,17997201,701902013151124579,666809743522000,2953385917183824922332,241322599027796544,229257442419019,1588051,1612523866596708850759875611,27735790,28163216001195384389932848739,263710,38,4⟩
private def box86113a0 := curve86113a0.asBox
private theorem pass86113a0 : window curve86113a0 box86113a0 qs29 0 5=true := by decide +kernel
private theorem no86113a0 {u v:ℤ} : ¬ Parameters curve86113a0 u v := by
  apply misses (b:=box86113a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86113a0
private def shape86113o0 : Shape 86113:=primeShape curve86113a0 (by
  constructor
  · change Nat.Prime 86113;norm_num
  · decide +kernel) no86113a0
theorem viaConic86113 : PowerfulEuclid.Cube.Primitive.SquareGoal 86113:=squareGoal (by decide +kernel) (clearNorm 86113 86113 (by norm_num) (by decide) (by decide) [shape86113o0] (by decide +kernel))
private def curve86161a0 : Chart := ⟨86161,24376391,6739920,325036080,24376391,1566537516973,81982009,6148319,13,5136545477041,-374,-147774462185641,263599,18,7⟩
private def box86161a0 := curve86161a0.asBox
private theorem pass86161a0 : window curve86161a0 box86161a0 qs29 0 8=true := by decide +kernel
private theorem no86161a0 {u v:ℤ} : ¬ Parameters curve86161a0 u v := by
  apply misses (b:=box86161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86161a0
private def shape86161o0 : Shape 86161:=primeShape curve86161a0 (by
  constructor
  · change Nat.Prime 86161;norm_num
  · decide +kernel) no86161a0
theorem viaConic86161 : PowerfulEuclid.Cube.Primitive.SquareGoal 86161:=squareGoal (by decide +kernel) (clearNorm 86161 86161 (by norm_num) (by decide) (by decide) [shape86161o0] (by decide +kernel))
private def curve86209a0 : Chart := ⟨86209,22519495,11557548,64903399316819083,3992490958140927,297512330020458921692,-21373324180251301,-1314766320921422,1225301,-120047297192325665977479835,-864070,84656152312756488569878749,263489,34,4⟩
private def box86209a0 := curve86209a0.asBox
private theorem pass86209a0 : window curve86209a0 box86209a0 qs29 0 5=true := by decide +kernel
private theorem no86209a0 {u v:ℤ} : ¬ Parameters curve86209a0 u v := by
  apply misses (b:=box86209a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86209a0
private def shape86209o0 : Shape 86209:=primeShape curve86209a0 (by
  constructor
  · change Nat.Prime 86209;norm_num
  · decide +kernel) no86209a0
theorem viaConic86209 : PowerfulEuclid.Cube.Primitive.SquareGoal 86209:=squareGoal (by decide +kernel) (clearNorm 86209 86209 (by norm_num) (by decide) (by decide) [shape86209o0] (by decide +kernel))
private def curve86257a0 : Chart := ⟨86257,15583752,19973033,117433467108044410153,21061795023307332,463476840406780047377328,12412209437307524568,2226140617260409,25843621,1266014305065701012344745285472,165338320,8099510447685736259767137365459,263379,16,11⟩
private def box86257a0 := curve86257a0.asBox
private theorem pass86257a0 : window curve86257a0 box86257a0 qs29 0 12=true := by decide +kernel
private theorem no86257a0 {u v:ℤ} : ¬ Parameters curve86257a0 u v := by
  apply misses (b:=box86257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass86257a0
private def shape86257o0 : Shape 86257:=primeShape curve86257a0 (by
  constructor
  · change Nat.Prime 86257;norm_num
  · decide +kernel) no86257a0
theorem viaConic86257 : PowerfulEuclid.Cube.Primitive.SquareGoal 86257:=squareGoal (by decide +kernel) (clearNorm 86257 86257 (by norm_num) (by decide) (by decide) [shape86257o0] (by decide +kernel))
private def ws : Array ℕ:=#[31,0,3,5,7,3,79,0,3,11,19,3,13,5,3,0,227,3,5,59,3,0,43,3,0,7,3,0,5,3,0,11]
private def accepted : List ℕ:=[85793,85889,86017,86113,86161,86209,86257]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(5361+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange5361 {b : ℕ} (lo : 85777≤b) (hi : b<86289) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-5361,by omega⟩
  have eq : 16*(5361+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic85793
  · exact viaConic85889
  · exact viaConic86017
  · exact viaConic86113
  · exact viaConic86161
  · exact viaConic86209
  · exact viaConic86257
#print axioms conicRange5361
end PrimeQuartic191889.AllSmall
