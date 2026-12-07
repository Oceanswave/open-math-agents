import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve115553a0 : Chart := ⟨115553,31286684,23750039,19793993899092480,16612237342441,110646119315033863834,9804335361549479,8228351834463,1063801,58301711864482629372342693,-1673354,-91708320217107772779614923,211515,10,10⟩
private def box115553a0 := curve115553a0.asBox
private theorem pass115553a0 : window curve115553a0 box115553a0 qs29 0 11=true := by decide +kernel
private theorem no115553a0 {u v:ℤ} : ¬ Parameters curve115553a0 u v := by
  apply misses (b:=box115553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115553a0
private def shape115553o0 : Shape 115553:=primeShape curve115553a0 (by
  constructor
  · change Nat.Prime 115553;norm_num
  · decide +kernel) no115553a0
theorem viaConic115553 : PowerfulEuclid.Cube.Primitive.SquareGoal 115553:=squareGoal (by decide +kernel) (clearNorm 115553 115553 (by norm_num) (by decide) (by decide) [shape115553o0] (by decide +kernel))
private def curve115601a0 : Chart := ⟨115601,39302980,346799,10839654958,395884355,67888806926320,4733112841,172862082,443,13132073445621273,1561,46273513879491664,211449,23,3⟩
private def box115601a0 := curve115601a0.asBox
private theorem pass115601a0 : window curve115601a0 box115601a0 qs29 0 4=true := by decide +kernel
private theorem no115601a0 {u v:ℤ} : ¬ Parameters curve115601a0 u v := by
  apply misses (b:=box115601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115601a0
private def shape115601o0 : Shape 115601:=primeShape curve115601a0 (by
  constructor
  · change Nat.Prime 115601;norm_num
  · decide +kernel) no115601a0
theorem viaConic115601 : PowerfulEuclid.Cube.Primitive.SquareGoal 115601:=squareGoal (by decide +kernel) (clearNorm 115601 115601 (by norm_num) (by decide) (by decide) [shape115601o0] (by decide +kernel))
private def curve115777a0 : Chart := ⟨115777,37596473,11765052,1857382156766635517,36016566591484928,11317245021354589628031,-421116048148006230,-8165876976695467,-2146612,5508010942628060823268618617,62366851,-160027661154066882037243465639,211208,60,1⟩
private def box115777a0 := curve115777a0.asBox
private theorem pass115777a0 : window curve115777a0 box115777a0 qs29 0 2=true := by decide +kernel
private theorem no115777a0 {u v:ℤ} : ¬ Parameters curve115777a0 u v := by
  apply misses (b:=box115777a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115777a0
private def shape115777o0 : Shape 115777:=primeShape curve115777a0 (by
  constructor
  · change Nat.Prime 115777;norm_num
  · decide +kernel) no115777a0
theorem viaConic115777 : PowerfulEuclid.Cube.Primitive.SquareGoal 115777:=squareGoal (by decide +kernel) (clearNorm 115777 115777 (by norm_num) (by decide) (by decide) [shape115777o0] (by decide +kernel))
private def curve115793a0 : Chart := ⟨115793,25138024,30341959,22850032300366997,1401504160695750,105510291402560452154,6804512105868322,417353984559833,-773284,-24296516959226879777937031,1855643,58304143910608062331265623,211186,17,7⟩
private def box115793a0 := curve115793a0.asBox
private theorem pass115793a0 : window curve115793a0 box115793a0 qs29 0 8=true := by decide +kernel
private theorem no115793a0 {u v:ℤ} : ¬ Parameters curve115793a0 u v := by
  apply misses (b:=box115793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115793a0
private def shape115793o0 : Shape 115793:=primeShape curve115793a0 (by
  constructor
  · change Nat.Prime 115793;norm_num
  · decide +kernel) no115793a0
theorem viaConic115793 : PowerfulEuclid.Cube.Primitive.SquareGoal 115793:=squareGoal (by decide +kernel) (clearNorm 115793 115793 (by norm_num) (by decide) (by decide) [shape115793o0] (by decide +kernel))
private def curve115873a0 : Chart := ⟨115873,35943409,16243344,76604432863805,42877229904,459148938711534539,-9532609005594,-5335616395,69263,-3957425625196765612785,-70474,4026617580961218252103,211077,13,6⟩
private def box115873a0 := curve115873a0.asBox
private theorem pass115873a0 : window curve115873a0 box115873a0 qs29 0 7=true := by decide +kernel
private theorem no115873a0 {u v:ℤ} : ¬ Parameters curve115873a0 u v := by
  apply misses (b:=box115873a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass115873a0
private def shape115873o0 : Shape 115873:=primeShape curve115873a0 (by
  constructor
  · change Nat.Prime 115873;norm_num
  · decide +kernel) no115873a0
theorem viaConic115873 : PowerfulEuclid.Cube.Primitive.SquareGoal 115873:=squareGoal (by decide +kernel) (clearNorm 115873 115873 (by norm_num) (by decide) (by decide) [shape115873o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,11,5,3,31,0,3,5,0,3,7,109,3,29,127,3,19,5,3,0,0,3,5,11,3,0,17,3,13,191,3,7]
private def accepted : List ℕ:=[115553,115601,115777,115793,115873]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7217+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7217 {b : ℕ} (lo : 115473≤b) (hi : b<115985) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7217,by omega⟩
  have eq : 16*(7217+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic115553
  · exact viaConic115601
  · exact viaConic115777
  · exact viaConic115793
  · exact viaConic115873
#print axioms conicRange7217
end PrimeQuartic191889.AllSmall
