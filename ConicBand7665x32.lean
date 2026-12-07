import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve122753a0 : Chart := ⟨122753,42869401,3448676,14840895624163737445291,11650391720897892323625,49302920110146094542693116,-7362589991162092108783,-5779776345690318447314,715262875,-17494793949716546834584639460894468,362143793,-8857765809114308561783840541011999,202140,21,10⟩
private def box122753a0 := curve122753a0.asBox
private theorem pass122753a0 : window curve122753a0 box122753a0 qs29 0 11=true := by decide +kernel
private theorem no122753a0 {u v:ℤ} : ¬ Parameters curve122753a0 u v := by
  apply misses (b:=box122753a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122753a0
private def shape122753o0 : Shape 122753:=primeShape curve122753a0 (by
  constructor
  · change Nat.Prime 122753;norm_num
  · decide +kernel) no122753a0
theorem viaConic122753 : PowerfulEuclid.Cube.Primitive.SquareGoal 122753:=squareGoal (by decide +kernel) (clearNorm 122753 122753 (by norm_num) (by decide) (by decide) [shape122753o0] (by decide +kernel))
private def curve122833a0 : Chart := ⟨122833,35019271,25038936,6134061144844,446427662625,34257066209461459,-2599406151361,-189180835496,-5049,73296220228124311091,59539,-864326333167417975450,202042,24,4⟩
private def box122833a0 := curve122833a0.asBox
private theorem pass122833a0 : window curve122833a0 box122833a0 qs29 0 5=true := by decide +kernel
private theorem no122833a0 {u v:ℤ} : ¬ Parameters curve122833a0 u v := by
  apply misses (b:=box122833a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122833a0
private def shape122833o0 : Shape 122833:=primeShape curve122833a0 (by
  constructor
  · change Nat.Prime 122833;norm_num
  · decide +kernel) no122833a0
theorem viaConic122833 : PowerfulEuclid.Cube.Primitive.SquareGoal 122833:=squareGoal (by decide +kernel) (clearNorm 122833 122833 (by norm_num) (by decide) (by decide) [shape122833o0] (by decide +kernel))
private def curve122849a0 : Chart := ⟨122849,13136960,41005393,877324426252830693,3436481770201088,3140713862335690486376,-115711656579373931,-453242821624339,-1467880,608045130431054071610022989,-17012611,7047194099291348911537363281,202022,26,5⟩
private def box122849a0 := curve122849a0.asBox
private theorem pass122849a0 : window curve122849a0 box122849a0 qs29 0 6=true := by decide +kernel
private theorem no122849a0 {u v:ℤ} : ¬ Parameters curve122849a0 u v := by
  apply misses (b:=box122849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122849a0
private def shape122849o0 : Shape 122849:=primeShape curve122849a0 (by
  constructor
  · change Nat.Prime 122849;norm_num
  · decide +kernel) no122849a0
theorem viaConic122849 : PowerfulEuclid.Cube.Primitive.SquareGoal 122849:=squareGoal (by decide +kernel) (clearNorm 122849 122849 (by norm_num) (by decide) (by decide) [shape122849o0] (by decide +kernel))
private def curve122929a0 : Chart := ⟨122929,19293183,38541140,929795036112892933247,13572146839274914293,3962706167912210525356680,184733947993986638426,2696547272240912477,-216387899,-170366550268186518169490892186780,-127932451,-100723794837639273879076774342319,201923,12,10⟩
private def box122929a0 := curve122929a0.asBox
private theorem pass122929a0 : window curve122929a0 box122929a0 qs29 0 11=true := by decide +kernel
private theorem no122929a0 {u v:ℤ} : ¬ Parameters curve122929a0 u v := by
  apply misses (b:=box122929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass122929a0
private def shape122929o0 : Shape 122929:=primeShape curve122929a0 (by
  constructor
  · change Nat.Prime 122929;norm_num
  · decide +kernel) no122929a0
theorem viaConic122929 : PowerfulEuclid.Cube.Primitive.SquareGoal 122929:=squareGoal (by decide +kernel) (clearNorm 122929 122929 (by norm_num) (by decide) (by decide) [shape122929o0] (by decide +kernel))
private def shape123041o0 : Shape 123041:=badShape 123041 41 164464 43159025 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def shape123041o1 : Shape 123041:=badShape 123041 41 26725295 33889336 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic123041 : PowerfulEuclid.Cube.Primitive.SquareGoal 123041:=squareGoal (by decide +kernel) (clearNorm 123041 41 (by norm_num) (by decide) (by decide) [shape123041o0,shape123041o1] (by decide +kernel))
private def curve123121a0 : Chart := ⟨123121,36824265,22590656,3069288526317241,368704666511568,17051927580737154507,-640274897465248,-76914353447543,-259706,923813324986758950025037,535611,-1905248930750475337427168,201687,23,4⟩
private def box123121a0 := curve123121a0.asBox
private theorem pass123121a0 : window curve123121a0 box123121a0 qs29 0 5=true := by decide +kernel
private theorem no123121a0 {u v:ℤ} : ¬ Parameters curve123121a0 u v := by
  apply misses (b:=box123121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass123121a0
private def shape123121o0 : Shape 123121:=primeShape curve123121a0 (by
  constructor
  · change Nat.Prime 123121;norm_num
  · decide +kernel) no123121a0
theorem viaConic123121 : PowerfulEuclid.Cube.Primitive.SquareGoal 123121:=squareGoal (by decide +kernel) (clearNorm 123121 123121 (by norm_num) (by decide) (by decide) [shape123121o0] (by decide +kernel))
private def ws : Array ℕ:=#[29,173,3,7,5,3,139,0,3,5,7,3,0,0,3,11,59,3,0,5,3,31,13,3,5,0,3,23,83,3,0,7]
private def accepted : List ℕ:=[122753,122833,122849,122929,123041,123121]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(7665+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange7665 {b : ℕ} (lo : 122641≤b) (hi : b<123153) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-7665,by omega⟩
  have eq : 16*(7665+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic122753
  · exact viaConic122833
  · exact viaConic122849
  · exact viaConic122929
  · exact viaConic123041
  · exact viaConic123121
#print axioms conicRange7665
end PrimeQuartic191889.AllSmall
