import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve15121a0 : Chart := ⟨15121,1854656,132615,27650385,1854656,37389633128,-1579346,-105935,-8,17085090865,-167,356651271807,972171,48,33⟩
private def box15121a0 := curve15121a0.asBox
private theorem pass15121a0 : window curve15121a0 box15121a0 qs29 0 34=true := by decide +kernel
private theorem no15121a0 {u v:ℤ} : ¬ Parameters curve15121a0 u v := by
  apply misses (b:=box15121a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15121a0
private def shape15121o0 : Shape 15121:=primeShape curve15121a0 (by
  constructor
  · change Nat.Prime 15121;norm_num
  · decide +kernel) no15121a0
theorem viaConic15121 : PowerfulEuclid.Cube.Primitive.SquareGoal 15121:=squareGoal (by decide +kernel) (clearNorm 15121 15121 (by norm_num) (by decide) (by decide) [shape15121o0] (by decide +kernel))
private def curve15137a0 : Chart := ⟨15137,1586167,975908,215782354715544130803388,52757498028611847969767,217302881285248712865966307,69916633742137710651301,17094199716564184866711,6772471403,476845015136415327367040520360841658,3325938299,234177009271225186576201316586498781,971400,83,33⟩
private def box15137a0 := curve15137a0.asBox
private theorem pass15137a0 : window curve15137a0 box15137a0 qs29 0 34=true := by decide +kernel
private theorem no15137a0 {u v:ℤ} : ¬ Parameters curve15137a0 u v := by
  apply misses (b:=box15137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15137a0
private def shape15137o0 : Shape 15137:=primeShape curve15137a0 (by
  constructor
  · change Nat.Prime 15137;norm_num
  · decide +kernel) no15137a0
theorem viaConic15137 : PowerfulEuclid.Cube.Primitive.SquareGoal 15137:=squareGoal (by decide +kernel) (clearNorm 15137 15137 (by norm_num) (by decide) (by decide) [shape15137o0] (by decide +kernel))
private def curve15217a0 : Chart := ⟨15217,1562473,1040328,18204001309,2910464909,19857195359892,585088685,93544274,1393,889045250673679,3893,2484603848436922,967568,76,33⟩
private def box15217a0 := curve15217a0.asBox
private theorem pass15217a0 : window curve15217a0 box15217a0 qs29 0 34=true := by decide +kernel
private theorem no15217a0 {u v:ℤ} : ¬ Parameters curve15217a0 u v := by
  apply misses (b:=box15217a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤33 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15217a0
private def shape15217o0 : Shape 15217:=primeShape curve15217a0 (by
  constructor
  · change Nat.Prime 15217;norm_num
  · decide +kernel) no15217a0
theorem viaConic15217 : PowerfulEuclid.Cube.Primitive.SquareGoal 15217:=squareGoal (by decide +kernel) (clearNorm 15217 15217 (by norm_num) (by decide) (by decide) [shape15217o0] (by decide +kernel))
private def curve15233a0 : Chart := ⟨15233,336089,1849804,45809157168567,11038703125,26521780353089164,18743524807223,4516656028,-97135,-1054089245712111894144,36164,392444365902432846449,966805,76,51⟩
private def box15233a0 := curve15233a0.asBox
private theorem pass15233a0 : window curve15233a0 box15233a0 qs29 0 52=true := by decide +kernel
private theorem no15233a0 {u v:ℤ} : ¬ Parameters curve15233a0 u v := by
  apply misses (b:=box15233a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤51 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15233a0
private def shape15233o0 : Shape 15233:=primeShape curve15233a0 (by
  constructor
  · change Nat.Prime 15233;norm_num
  · decide +kernel) no15233a0
theorem viaConic15233 : PowerfulEuclid.Cube.Primitive.SquareGoal 15233:=squareGoal (by decide +kernel) (clearNorm 15233 15233 (by norm_num) (by decide) (by decide) [shape15233o0] (by decide +kernel))
private def curve15313a0 : Chart := ⟨15313,1316744,1362681,13561824393809635,62440166364422,15487628481605833542,3010847709591642,13862281830655,2051887,7055195210553167481827515,995715,3423660123133460643382352,963015,59,42⟩
private def box15313a0 := curve15313a0.asBox
private theorem pass15313a0 : window curve15313a0 box15313a0 qs29 0 43=true := by decide +kernel
private theorem no15313a0 {u v:ℤ} : ¬ Parameters curve15313a0 u v := by
  apply misses (b:=box15313a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤42 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15313a0
private def shape15313o0 : Shape 15313:=primeShape curve15313a0 (by
  constructor
  · change Nat.Prime 15313;norm_num
  · decide +kernel) no15313a0
theorem viaConic15313 : PowerfulEuclid.Cube.Primitive.SquareGoal 15313:=squareGoal (by decide +kernel) (clearNorm 15313 15313 (by norm_num) (by decide) (by decide) [shape15313o0] (by decide +kernel))
private def curve15329a0 : Chart := ⟨15329,1800983,598700,1372728282726292,318989992481783,1638950245878539075,-210333508812807,-48876595054640,-23337,5860500146649742553023,-2167832,544396441441145164254401,962261,111,20⟩
private def box15329a0 := curve15329a0.asBox
private theorem pass15329a0 : window curve15329a0 box15329a0 qs29 0 21=true := by decide +kernel
private theorem no15329a0 {u v:ℤ} : ¬ Parameters curve15329a0 u v := by
  apply misses (b:=box15329a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤20 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15329a0
private def shape15329o0 : Shape 15329:=primeShape curve15329a0 (by
  constructor
  · change Nat.Prime 15329;norm_num
  · decide +kernel) no15329a0
theorem viaConic15329 : PowerfulEuclid.Cube.Primitive.SquareGoal 15329:=squareGoal (by decide +kernel) (clearNorm 15329 15329 (by norm_num) (by decide) (by decide) [shape15329o0] (by decide +kernel))
private def curve15361a0 : Chart := ⟨15361,1382040,1309409,1182161,6282,1382716362,38201,203,7,312772993,-34,-1519183109,960757,71,32⟩
private def box15361a0 := curve15361a0.asBox
private theorem pass15361a0 : window curve15361a0 box15361a0 qs29 0 33=true := by decide +kernel
private theorem no15361a0 {u v:ℤ} : ¬ Parameters curve15361a0 u v := by
  apply misses (b:=box15361a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15361a0
private def shape15361o0 : Shape 15361:=primeShape curve15361a0 (by
  constructor
  · change Nat.Prime 15361;norm_num
  · decide +kernel) no15361a0
theorem viaConic15361 : PowerfulEuclid.Cube.Primitive.SquareGoal 15361:=squareGoal (by decide +kernel) (clearNorm 15361 15361 (by norm_num) (by decide) (by decide) [shape15361o0] (by decide +kernel))
private def curve15377a0 : Chart := ⟨15377,1906252,46127,5011665923,11470678,6919059696008,-1895528524,-4338477,-1091,2855091552204556,1430,-3742237323237869,960007,47,30⟩
private def box15377a0 := curve15377a0.asBox
private theorem pass15377a0 : window curve15377a0 box15377a0 qs29 0 31=true := by decide +kernel
private theorem no15377a0 {u v:ℤ} : ¬ Parameters curve15377a0 u v := by
  apply misses (b:=box15377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤30 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15377a0
private def shape15377o0 : Shape 15377:=primeShape curve15377a0 (by
  constructor
  · change Nat.Prime 15377;norm_num
  · decide +kernel) no15377a0
theorem viaConic15377 : PowerfulEuclid.Cube.Primitive.SquareGoal 15377:=squareGoal (by decide +kernel) (clearNorm 15377 15377 (by norm_num) (by decide) (by decide) [shape15377o0] (by decide +kernel))
private def curve15473a0 : Chart := ⟨15473,1851356,526241,6811544879685,71206,9268097418836308,2707073962169,28299,-21404,-78838804778618435519,-64055,-235938125588413562286,955536,46,38⟩
private def box15473a0 := curve15473a0.asBox
private theorem pass15473a0 : window curve15473a0 box15473a0 qs29 0 39=true := by decide +kernel
private theorem no15473a0 {u v:ℤ} : ¬ Parameters curve15473a0 u v := by
  apply misses (b:=box15473a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15473a0
private def shape15473o0 : Shape 15473:=primeShape curve15473a0 (by
  constructor
  · change Nat.Prime 15473;norm_num
  · decide +kernel) no15473a0
theorem viaConic15473 : PowerfulEuclid.Cube.Primitive.SquareGoal 15473:=squareGoal (by decide +kernel) (clearNorm 15473 15473 (by norm_num) (by decide) (by decide) [shape15473o0] (by decide +kernel))
private def curve15569a0 : Chart := ⟨15569,1903385,388528,92595077391922150851,42417514890492343085,99210236064681727770400,5364912791501495158,2457649743695338581,172204937,989867006646561841162026825101,-81716644,-469722942899614590017369202285,951114,65,41⟩
private def box15569a0 := curve15569a0.asBox
private theorem pass15569a0 : window curve15569a0 box15569a0 qs29 0 42=true := by decide +kernel
private theorem no15569a0 {u v:ℤ} : ¬ Parameters curve15569a0 u v := by
  apply misses (b:=box15569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤41 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15569a0
private def shape15569o0 : Shape 15569:=primeShape curve15569a0 (by
  constructor
  · change Nat.Prime 15569;norm_num
  · decide +kernel) no15569a0
theorem viaConic15569 : PowerfulEuclid.Cube.Primitive.SquareGoal 15569:=squareGoal (by decide +kernel) (clearNorm 15569 15569 (by norm_num) (by decide) (by decide) [shape15569o0] (by decide +kernel))
private def curve15601a0 : Chart := ⟨15601,688545,1822924,150208836865427,81006630705,124463101874225400,18257173377620,9845972663,-126333,-1911153131001801987472,-275995,-4175225067012121453083,949651,74,39⟩
private def box15601a0 := curve15601a0.asBox
private theorem pass15601a0 : window curve15601a0 box15601a0 qs29 0 40=true := by decide +kernel
private theorem no15601a0 {u v:ℤ} : ¬ Parameters curve15601a0 u v := by
  apply misses (b:=box15601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤39 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass15601a0
private def shape15601o0 : Shape 15601:=primeShape curve15601a0 (by
  constructor
  · change Nat.Prime 15601;norm_num
  · decide +kernel) no15601a0
theorem viaConic15601 : PowerfulEuclid.Cube.Primitive.SquareGoal 15601:=squareGoal (by decide +kernel) (clearNorm 15601 15601 (by norm_num) (by decide) (by decide) [shape15601o0] (by decide +kernel))
private def ws : Array ℕ:=#[0,0,3,7,5,3,0,0,3,5,7,3,0,0,3,0,0,3,19,5,3,13,0,3,5,11,3,103,0,3,0,7]
private def accepted : List ℕ:=[15121,15137,15217,15233,15313,15329,15361,15377,15473,15569,15601]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(945+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange945 {b : ℕ} (lo : 15121≤b) (hi : b<15633) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-945,by omega⟩
  have eq : 16*(945+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic15121
  · exact viaConic15137
  · exact viaConic15217
  · exact viaConic15233
  · exact viaConic15313
  · exact viaConic15329
  · exact viaConic15361
  · exact viaConic15377
  · exact viaConic15473
  · exact viaConic15569
  · exact viaConic15601
#print axioms conicRange945
end PrimeQuartic191889.AllSmall
