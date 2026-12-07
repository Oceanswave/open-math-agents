import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve72977a0 : Chart := ⟨72977,19286777,4082848,78006291492721,87079815664,342496813863775771,-17227961403742,-19231880847,-51838,3921110052643943757479,169331,-12808470356191435634046,298564,26,6⟩
private def box72977a0 := curve72977a0.asBox
private theorem pass72977a0 : window curve72977a0 box72977a0 qs29 0 7=true := by decide +kernel
private theorem no72977a0 {u v:ℤ} : ¬ Parameters curve72977a0 u v := by
  apply misses (b:=box72977a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass72977a0
private def shape72977o0 : Shape 72977:=primeShape curve72977a0 (by
  constructor
  · change Nat.Prime 72977;norm_num
  · decide +kernel) no72977a0
theorem viaConic72977 : PowerfulEuclid.Cube.Primitive.SquareGoal 72977:=squareGoal (by decide +kernel) (clearNorm 72977 72977 (by norm_num) (by decide) (by decide) [shape72977o0] (by decide +kernel))
private def curve73009a0 : Chart := ⟨73009,2528748,19564415,15325335597559,68276196,24369566275915050,-3134258041253,-13963493,21997,-109631664973613187184,22529,-112283119524959380555,298466,22,18⟩
private def box73009a0 := curve73009a0.asBox
private theorem pass73009a0 : window curve73009a0 box73009a0 qs29 0 19=true := by decide +kernel
private theorem no73009a0 {u v:ℤ} : ¬ Parameters curve73009a0 u v := by
  apply misses (b:=box73009a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73009a0
private def shape73009o0 : Shape 73009:=primeShape curve73009a0 (by
  constructor
  · change Nat.Prime 73009;norm_num
  · decide +kernel) no73009a0
theorem viaConic73009 : PowerfulEuclid.Cube.Primitive.SquareGoal 73009:=squareGoal (by decide +kernel) (clearNorm 73009 73009 (by norm_num) (by decide) (by decide) [shape73009o0] (by decide +kernel))
private def curve73121a0 : Chart := ⟨73121,7409545,18331756,43332208716211,3328013138560,92430731652956455,-13086091463088,-1005041875589,34348,-958775593392475417293,48909,-1365225209538621759182,298123,21,16⟩
private def box73121a0 := curve73121a0.asBox
private theorem pass73121a0 : window curve73121a0 box73121a0 qs29 0 17=true := by decide +kernel
private theorem no73121a0 {u v:ℤ} : ¬ Parameters curve73121a0 u v := by
  apply misses (b:=box73121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73121a0
private def shape73121o0 : Shape 73121:=primeShape curve73121a0 (by
  constructor
  · change Nat.Prime 73121;norm_num
  · decide +kernel) no73121a0
theorem viaConic73121 : PowerfulEuclid.Cube.Primitive.SquareGoal 73121:=squareGoal (by decide +kernel) (clearNorm 73121 73121 (by norm_num) (by decide) (by decide) [shape73121o0] (by decide +kernel))
private def curve73361a0 : Chart := ⟨73361,16116505,11622184,1322173034872782758390369323,480625737468818019484524381,3111252770724057946229041677784,-69633954973457560040547628,-25312776829704993747657329,89004101869,-14584048004682888127351786211584706003603,-466457540337,76432872390913161921093012336020850290548,297392,26,14⟩
private def box73361a0 := curve73361a0.asBox
private theorem pass73361a0 : window curve73361a0 box73361a0 qs29 0 15=true := by decide +kernel
private theorem no73361a0 {u v:ℤ} : ¬ Parameters curve73361a0 u v := by
  apply misses (b:=box73361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass73361a0
private def shape73361o0 : Shape 73361:=primeShape curve73361a0 (by
  constructor
  · change Nat.Prime 73361;norm_num
  · decide +kernel) no73361a0
theorem viaConic73361 : PowerfulEuclid.Cube.Primitive.SquareGoal 73361:=squareGoal (by decide +kernel) (clearNorm 73361 73361 (by norm_num) (by decide) (by decide) [shape73361o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,5,3,43,7,3,5,0,3,191,19,3,71,211,3,11,5,3,7,167,3,5,0,3,23,7,3,271,29,3]
private def accepted : List ℕ:=[72977,73009,73121,73361]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4561+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4561 {b : ℕ} (lo : 72977≤b) (hi : b<73489) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4561,by omega⟩
  have eq : 16*(4561+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic72977
  · exact viaConic73009
  · exact viaConic73121
  · exact viaConic73361
#print axioms conicRange4561
end PrimeQuartic191889.AllSmall
