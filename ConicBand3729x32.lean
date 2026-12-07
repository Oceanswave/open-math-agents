import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve59729a0 : Chart := ⟨59729,13918700,4399567,2007,100,7359350,863,43,0,1,1,3164483,346968,22,11⟩
private def box59729a0 := curve59729a0.asBox
private theorem pass59729a0 : window curve59729a0 box59729a0 qs29 0 12=true := by decide +kernel
private theorem no59729a0 {u v:ℤ} : ¬ Parameters curve59729a0 u v := by
  apply misses (b:=box59729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59729a0
private def shape59729o0 : Shape 59729:=primeShape curve59729a0 (by
  constructor
  · change Nat.Prime 59729;norm_num
  · decide +kernel) no59729a0
theorem viaConic59729 : PowerfulEuclid.Cube.Primitive.SquareGoal 59729:=squareGoal (by decide +kernel) (clearNorm 59729 59729 (by norm_num) (by decide) (by decide) [shape59729o0] (by decide +kernel))
private def curve59809a0 : Chart := ⟨59809,12233520,8017777,6638341520778373,3474887785848,23210591351305187328,-354630397062093,-185633841131,671132,-832167055870897646406783,1514679,-1878119302938133446418558,346619,22,12⟩
private def box59809a0 := curve59809a0.asBox
private theorem pass59809a0 : window curve59809a0 box59809a0 qs29 0 13=true := by decide +kernel
private theorem no59809a0 {u v:ℤ} : ¬ Parameters curve59809a0 u v := by
  apply misses (b:=box59809a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59809a0
private def shape59809o0 : Shape 59809:=primeShape curve59809a0 (by
  constructor
  · change Nat.Prime 59809;norm_num
  · decide +kernel) no59809a0
theorem viaConic59809 : PowerfulEuclid.Cube.Primitive.SquareGoal 59809:=squareGoal (by decide +kernel) (clearNorm 59809 59809 (by norm_num) (by decide) (by decide) [shape59809o0] (by decide +kernel))
private def curve59921a0 : Chart := ⟨59921,10586095,10152956,853134811264946096,10185791855967,2775751503242650559159,-134438062482941519,-1605089962207,-11747287,5138338895374615896973886410,1195132,-522758424196740527934849537,346133,19,17⟩
private def box59921a0 := curve59921a0.asBox
private theorem pass59921a0 : window curve59921a0 box59921a0 qs29 0 18=true := by decide +kernel
private theorem no59921a0 {u v:ℤ} : ¬ Parameters curve59921a0 u v := by
  apply misses (b:=box59921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass59921a0
private def shape59921o0 : Shape 59921:=primeShape curve59921a0 (by
  constructor
  · change Nat.Prime 59921;norm_num
  · decide +kernel) no59921a0
theorem viaConic59921 : PowerfulEuclid.Cube.Primitive.SquareGoal 59921:=squareGoal (by decide +kernel) (clearNorm 59921 59921 (by norm_num) (by decide) (by decide) [shape59921o0] (by decide +kernel))
private def curve60017a0 : Chart := ⟨60017,12597793,7581508,5727552066615816031,30453343239217581,20263570261488754265032,-2131325938081128413,-11332240997921192,22438553,-169196602509077374933896765970,40434732,-304895742509112384506952540463,345718,22,12⟩
private def box60017a0 := curve60017a0.asBox
private theorem pass60017a0 : window curve60017a0 box60017a0 qs29 0 13=true := by decide +kernel
private theorem no60017a0 {u v:ℤ} : ¬ Parameters curve60017a0 u v := by
  apply misses (b:=box60017a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60017a0
private def shape60017o0 : Shape 60017:=primeShape curve60017a0 (by
  constructor
  · change Nat.Prime 60017;norm_num
  · decide +kernel) no60017a0
theorem viaConic60017 : PowerfulEuclid.Cube.Primitive.SquareGoal 60017:=squareGoal (by decide +kernel) (clearNorm 60017 60017 (by norm_num) (by decide) (by decide) [shape60017o0] (by decide +kernel))
private def curve60161a0 : Chart := ⟨60161,14069284,4449575,45860332,1785375,169754547454,2445833,95218,-80,-724270856239,-79,-715217470536,345097,18,13⟩
private def box60161a0 := curve60161a0.asBox
private theorem pass60161a0 : window curve60161a0 box60161a0 qs29 0 14=true := by decide +kernel
private theorem no60161a0 {u v:ℤ} : ¬ Parameters curve60161a0 u v := by
  apply misses (b:=box60161a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass60161a0
private def shape60161o0 : Shape 60161:=primeShape curve60161a0 (by
  constructor
  · change Nat.Prime 60161;norm_num
  · decide +kernel) no60161a0
theorem viaConic60161 : PowerfulEuclid.Cube.Primitive.SquareGoal 60161:=squareGoal (by decide +kernel) (clearNorm 60161 60161 (by norm_num) (by decide) (by decide) [shape60161o0] (by decide +kernel))
private def ws : Array ℕ:=#[5,37,3,211,0,3,13,23,3,0,5,3,7,11,3,5,0,3,167,7,3,29,0,3,11,5,3,19,47,3,5,0]
private def accepted : List ℕ:=[59729,59809,59921,60017,60161]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3729+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3729 {b : ℕ} (lo : 59665≤b) (hi : b<60177) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3729,by omega⟩
  have eq : 16*(3729+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact viaConic59729
  · exact viaConic59809
  · exact viaConic59921
  · exact viaConic60017
  · exact viaConic60161
#print axioms conicRange3729
end PrimeQuartic191889.AllSmall
