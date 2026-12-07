import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve17681a0 : Chart := ⟨17681,2349295,90596,223288484,138177765,258234071915,75121015,46487189,197,17114920719324,360,31275997253587,864566,63,39⟩
private def box17681a0 := curve17681a0.asBox
private theorem pass17681a0 : window curve17681a0 box17681a0 qs29 0 40=true := by decide +kernel
private theorem no17681a0 {u v:ℤ} : ¬ Parameters curve17681a0 u v := by
  apply misses (b:=box17681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17681a0
private def shape17681o0 : Shape 17681:=primeShape curve17681a0 (by
  constructor
  · change Nat.Prime 17681;norm_num
  · decide +kernel) no17681a0
theorem viaConic17681 : PowerfulEuclid.Cube.Primitive.SquareGoal 17681:=squareGoal (by decide +kernel) (clearNorm 17681 17681 (by norm_num) (by decide) (by decide) [shape17681o0] (by decide +kernel))
private def curve17713a0 : Chart := ⟨17713,2185524,883711,300597428,66733875,390248358054,115263465,25588967,-363,-54319294439974,95,14215793310737,863394,51,39⟩
private def box17713a0 := curve17713a0.asBox
private theorem pass17713a0 : window curve17713a0 box17713a0 qs29 0 40=true := by decide +kernel
private theorem no17713a0 {u v:ℤ} : ¬ Parameters curve17713a0 u v := by
  apply misses (b:=box17713a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17713a0
private def shape17713o0 : Shape 17713:=primeShape curve17713a0 (by
  constructor
  · change Nat.Prime 17713;norm_num
  · decide +kernel) no17713a0
theorem viaConic17713 : PowerfulEuclid.Cube.Primitive.SquareGoal 17713:=squareGoal (by decide +kernel) (clearNorm 17713 17713 (by norm_num) (by decide) (by decide) [shape17713o0] (by decide +kernel))
private def curve17729a0 : Chart := ⟨17729,1871480,1438783,190984678098133,564795043540,260675117020597760,-71641676008859,-211864448623,23978,-2344659292363127203015,-923641,90317101236865925970472,862810,118,14⟩
private def box17729a0 := curve17729a0.asBox
private theorem pass17729a0 : window curve17729a0 box17729a0 qs29 0 15=true := by decide +kernel
private theorem no17729a0 {u v:ℤ} : ¬ Parameters curve17729a0 u v := by
  apply misses (b:=box17729a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17729a0
private def shape17729o0 : Shape 17729:=primeShape curve17729a0 (by
  constructor
  · change Nat.Prime 17729;norm_num
  · decide +kernel) no17729a0
theorem viaConic17729 : PowerfulEuclid.Cube.Primitive.SquareGoal 17729:=squareGoal (by decide +kernel) (clearNorm 17729 17729 (by norm_num) (by decide) (by decide) [shape17729o0] (by decide +kernel))
private def curve17761a0 : Chart := ⟨17761,399959,2332980,154779912,1442897,92405940445,-2029553,-18920,81,-98145572311,-226,273838263485,861643,112,29⟩
private def box17761a0 := curve17761a0.asBox
private theorem pass17761a0 : window curve17761a0 box17761a0 qs29 0 30=true := by decide +kernel
private theorem no17761a0 {u v:ℤ} : ¬ Parameters curve17761a0 u v := by
  apply misses (b:=box17761a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤29 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17761a0
private def shape17761o0 : Shape 17761:=primeShape curve17761a0 (by
  constructor
  · change Nat.Prime 17761;norm_num
  · decide +kernel) no17761a0
theorem viaConic17761 : PowerfulEuclid.Cube.Primitive.SquareGoal 17761:=squareGoal (by decide +kernel) (clearNorm 17761 17761 (by norm_num) (by decide) (by decide) [shape17761o0] (by decide +kernel))
private def curve17921a0 : Chart := ⟨17921,1965031,1376300,6070571584996266522775832,1540719512674995910984875,6481140589606207537358679337,-1503972312782550944510395,-381710265068630027741407,2931099426,-4706436995668088227189172124156803813,-78820281323,126560936397090218119620649253782345323,855867,74,31⟩
private def box17921a0 := curve17921a0.asBox
private theorem pass17921a0 : window curve17921a0 box17921a0 qs29 0 32=true := by decide +kernel
private theorem no17921a0 {u v:ℤ} : ¬ Parameters curve17921a0 u v := by
  apply misses (b:=box17921a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤31 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass17921a0
private def shape17921o0 : Shape 17921:=primeShape curve17921a0 (by
  constructor
  · change Nat.Prime 17921;norm_num
  · decide +kernel) no17921a0
theorem viaConic17921 : PowerfulEuclid.Cube.Primitive.SquareGoal 17921:=squareGoal (by decide +kernel) (clearNorm 17921 17921 (by norm_num) (by decide) (by decide) [shape17921o0] (by decide +kernel))
private def curve18049a0 : Chart := ⟨18049,2052468,1291175,25344928905040278,57162949256347,36258605592754728480,-1042228307021305,-2350641584003,-1678859,2503208982881550859595328,-4761613,7099650676206620111164957,851311,80,20⟩
private def box18049a0 := curve18049a0.asBox
private theorem pass18049a0 : window curve18049a0 box18049a0 qs29 0 21=true := by decide +kernel
private theorem no18049a0 {u v:ℤ} : ¬ Parameters curve18049a0 u v := by
  apply misses (b:=box18049a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18049a0
private def shape18049o0 : Shape 18049:=primeShape curve18049a0 (by
  constructor
  · change Nat.Prime 18049;norm_num
  · decide +kernel) no18049a0
theorem viaConic18049 : PowerfulEuclid.Cube.Primitive.SquareGoal 18049:=squareGoal (by decide +kernel) (clearNorm 18049 18049 (by norm_num) (by decide) (by decide) [shape18049o0] (by decide +kernel))
private def curve18097a0 : Chart := ⟨18097,2370212,555777,463100589,1906624,712271508686,-68684293,-282779,42,-4436872633565,727,-76800152490518,849617,49,27⟩
private def box18097a0 := curve18097a0.asBox
private theorem pass18097a0 : window curve18097a0 box18097a0 qs29 0 28=true := by decide +kernel
private theorem no18097a0 {u v:ℤ} : ¬ Parameters curve18097a0 u v := by
  apply misses (b:=box18097a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤27 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18097a0
private def shape18097o0 : Shape 18097:=primeShape curve18097a0 (by
  constructor
  · change Nat.Prime 18097;norm_num
  · decide +kernel) no18097a0
theorem viaConic18097 : PowerfulEuclid.Cube.Primitive.SquareGoal 18097:=squareGoal (by decide +kernel) (clearNorm 18097 18097 (by norm_num) (by decide) (by decide) [shape18097o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,3,0,0,3,0,29,3,11,5,3,7,61,3,5,0,3,13,7,3,47,43,3,0,5,3,0,59,3,5,11,3]
private def accepted : List ℕ:=[17681,17713,17729,17761,17921,18049,18097]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1105+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1105 {b : ℕ} (lo : 17681≤b) (hi : b<18193) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1105,by omega⟩
  have eq : 16*(1105+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic17681
  · exact viaConic17713
  · exact viaConic17729
  · exact viaConic17761
  · exact viaConic17921
  · exact viaConic18049
  · exact viaConic18097
#print axioms conicRange1105
end PrimeQuartic191889.AllSmall
