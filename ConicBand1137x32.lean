import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve18257a0 : Chart := ⟨18257,2456768,222887,1071,64,1666552,251,15,0,1,1,390574,844026,44,28⟩
private def box18257a0 := curve18257a0.asBox
private theorem pass18257a0 : window curve18257a0 box18257a0 qs29 0 29=true := by decide +kernel
private theorem no18257a0 {u v:ℤ} : ¬ Parameters curve18257a0 u v := by
  apply misses (b:=box18257a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18257a0
private def shape18257o0 : Shape 18257:=primeShape curve18257a0 (by
  constructor
  · change Nat.Prime 18257;norm_num
  · decide +kernel) no18257a0
theorem viaConic18257 : PowerfulEuclid.Cube.Primitive.SquareGoal 18257:=squareGoal (by decide +kernel) (clearNorm 18257 18257 (by norm_num) (by decide) (by decide) [shape18257o0] (by decide +kernel))
private def curve18289a0 : Chart := ⟨18289,2434455,436888,4800399336356,1373337666729,6763669737312051,-73873620581,-21134372083,48102,-5006768886988009993,-2645,275308796018529093,842919,43,38⟩
private def box18289a0 := curve18289a0.asBox
private theorem pass18289a0 : window curve18289a0 box18289a0 qs29 0 39=true := by decide +kernel
private theorem no18289a0 {u v:ℤ} : ¬ Parameters curve18289a0 u v := by
  apply misses (b:=box18289a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤38 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18289a0
private def shape18289o0 : Shape 18289:=primeShape curve18289a0 (by
  constructor
  · change Nat.Prime 18289;norm_num
  · decide +kernel) no18289a0
theorem viaConic18289 : PowerfulEuclid.Cube.Primitive.SquareGoal 18289:=squareGoal (by decide +kernel) (clearNorm 18289 18289 (by norm_num) (by decide) (by decide) [shape18289o0] (by decide +kernel))
private def curve18353a0 : Chart := ⟨18353,2119304,1300169,13923256609,39753500,20233621575268,3062422629,8743789,-547,-2434362489207619,6705,29839854643760668,840713,107,14⟩
private def box18353a0 := curve18353a0.asBox
private theorem pass18353a0 : window curve18353a0 box18353a0 qs29 0 15=true := by decide +kernel
private theorem no18353a0 {u v:ℤ} : ¬ Parameters curve18353a0 u v := by
  apply misses (b:=box18353a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤14 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18353a0
private def shape18353o0 : Shape 18353:=primeShape curve18353a0 (by
  constructor
  · change Nat.Prime 18353;norm_num
  · decide +kernel) no18353a0
theorem viaConic18353 : PowerfulEuclid.Cube.Primitive.SquareGoal 18353:=squareGoal (by decide +kernel) (clearNorm 18353 18353 (by norm_num) (by decide) (by decide) [shape18353o0] (by decide +kernel))
private def curve18401a0 : Chart := ⟨18401,781324,2370665,5576150720168,44852393377,4806939573351430,-2279459429689,-18335087439,-1697,3334631651337510657,-476833,936984333648921166240,839068,612,3⟩
private def box18401a0 := curve18401a0.asBox
private theorem pass18401a0 : window curve18401a0 box18401a0 qs29 0 4=true := by decide +kernel
private theorem no18401a0 {u v:ℤ} : ¬ Parameters curve18401a0 u v := by
  apply misses (b:=box18401a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤3 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18401a0
private def shape18401o0 : Shape 18401:=primeShape curve18401a0 (by
  constructor
  · change Nat.Prime 18401;norm_num
  · decide +kernel) no18401a0
theorem viaConic18401 : PowerfulEuclid.Cube.Primitive.SquareGoal 18401:=squareGoal (by decide +kernel) (clearNorm 18401 18401 (by norm_num) (by decide) (by decide) [shape18401o0] (by decide +kernel))
private def curve18433a0 : Chart := ⟨18433,2211984,1170559,6884176621,82798848,10172536121892,-1319973346,-15875867,743,-1449209632472458,-2750,5363831075772893,837975,81,18⟩
private def box18433a0 := curve18433a0.asBox
private theorem pass18433a0 : window curve18433a0 box18433a0 qs29 0 19=true := by decide +kernel
private theorem no18433a0 {u v:ℤ} : ¬ Parameters curve18433a0 u v := by
  apply misses (b:=box18433a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤18 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18433a0
private def shape18433o0 : Shape 18433:=primeShape curve18433a0 (by
  constructor
  · change Nat.Prime 18433;norm_num
  · decide +kernel) no18433a0
theorem viaConic18433 : PowerfulEuclid.Cube.Primitive.SquareGoal 18433:=squareGoal (by decide +kernel) (clearNorm 18433 18433 (by norm_num) (by decide) (by decide) [shape18433o0] (by decide +kernel))
private def curve18481a0 : Chart := ⟨18481,870704,2356695,1215,16,1092476,-76,-1,0,1,1,-68338,836342,73,32⟩
private def box18481a0 := curve18481a0.asBox
private theorem pass18481a0 : window curve18481a0 box18481a0 qs29 0 33=true := by decide +kernel
private theorem no18481a0 {u v:ℤ} : ¬ Parameters curve18481a0 u v := by
  apply misses (b:=box18481a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤32 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18481a0
private def shape18481o0 : Shape 18481:=primeShape curve18481a0 (by
  constructor
  · change Nat.Prime 18481;norm_num
  · decide +kernel) no18481a0
theorem viaConic18481 : PowerfulEuclid.Cube.Primitive.SquareGoal 18481:=squareGoal (by decide +kernel) (clearNorm 18481 18481 (by norm_num) (by decide) (by decide) [shape18481o0] (by decide +kernel))
private def curve18593a0 : Chart := ⟨18593,2206321,1248896,8851040204244007,33645509456,13147032250797995953,3052469025453590,11603367863,786447,3565776682012478000381335,-3154292,-14301664145019948269595843,832561,58,26⟩
private def box18593a0 := curve18593a0.asBox
private theorem pass18593a0 : window curve18593a0 box18593a0 qs29 0 27=true := by decide +kernel
private theorem no18593a0 {u v:ℤ} : ¬ Parameters curve18593a0 u v := by
  apply misses (b:=box18593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤26 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass18593a0
private def shape18593o0 : Shape 18593:=primeShape curve18593a0 (by
  constructor
  · change Nat.Prime 18593;norm_num
  · decide +kernel) no18593a0
theorem viaConic18593 : PowerfulEuclid.Cube.Primitive.SquareGoal 18593:=squareGoal (by decide +kernel) (clearNorm 18593 18593 (by norm_num) (by decide) (by decide) [shape18593o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,131,3,29,0,3,0,5,3,11,0,3,5,0,3,0,19,3,0,53,3,7,5,3,13,0,3,5,7,3,71,11]
private def accepted : List ℕ:=[18257,18289,18353,18401,18433,18481,18593]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1137+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1137 {b : ℕ} (lo : 18193≤b) (hi : b<18705) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1137,by omega⟩
  have eq : 16*(1137+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic18257
  · exact viaConic18289
  · exact viaConic18353
  · exact viaConic18401
  · exact viaConic18433
  · exact viaConic18481
  · exact viaConic18593
#print axioms conicRange1137
end PrimeQuartic191889.AllSmall
