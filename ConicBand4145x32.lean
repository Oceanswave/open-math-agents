import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve66337a0 : Chart := ⟨66337,15566112,7044047,148439725939,3640716054,578938065758214,32932954338,807732127,1597,205124516360887411,7503,963712740297894956,320709,19,11⟩
private def box66337a0 := curve66337a0.asBox
private theorem pass66337a0 : window curve66337a0 box66337a0 qs29 0 12=true := by decide +kernel
private theorem no66337a0 {u v:ℤ} : ¬ Parameters curve66337a0 u v := by
  apply misses (b:=box66337a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66337a0
private def shape66337o0 : Shape 66337:=primeShape curve66337a0 (by
  constructor
  · change Nat.Prime 66337;norm_num
  · decide +kernel) no66337a0
theorem viaConic66337 : PowerfulEuclid.Cube.Primitive.SquareGoal 66337:=squareGoal (by decide +kernel) (clearNorm 66337 66337 (by norm_num) (by decide) (by decide) [shape66337o0] (by decide +kernel))
private def curve66449a0 : Chart := ⟨66449,16666193,3954940,5136305910432599,431569490271056,20470558003394989775,-1070940501222769,-89983979592137,-645061,2753245437010548785782319,798241,-3407047381386779658530998,320303,14,13⟩
private def box66449a0 := curve66449a0.asBox
private theorem pass66449a0 : window curve66449a0 box66449a0 qs29 0 14=true := by decide +kernel
private theorem no66449a0 {u v:ℤ} : ¬ Parameters curve66449a0 u v := by
  apply misses (b:=box66449a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤13 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66449a0
private def shape66449o0 : Shape 66449:=primeShape curve66449a0 (by
  constructor
  · change Nat.Prime 66449;norm_num
  · decide +kernel) no66449a0
theorem viaConic66449 : PowerfulEuclid.Cube.Primitive.SquareGoal 66449:=squareGoal (by decide +kernel) (clearNorm 66449 66449 (by norm_num) (by decide) (by decide) [shape66449o0] (by decide +kernel))
private def curve66529a0 : Chart := ⟨66529,13716108,10311785,46300987154666,5287491543321,154828572428409660,-18209601802265,-2079504594904,21749,-1324343368736235289123,-201476,12268306798450583526201,320014,53,5⟩
private def box66529a0 := curve66529a0.asBox
private theorem pass66529a0 : window curve66529a0 box66529a0 qs29 0 6=true := by decide +kernel
private theorem no66529a0 {u v:ℤ} : ¬ Parameters curve66529a0 u v := by
  apply misses (b:=box66529a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66529a0
private def shape66529o0 : Shape 66529:=primeShape curve66529a0 (by
  constructor
  · change Nat.Prime 66529;norm_num
  · decide +kernel) no66529a0
theorem viaConic66529 : PowerfulEuclid.Cube.Primitive.SquareGoal 66529:=squareGoal (by decide +kernel) (clearNorm 66529 66529 (by norm_num) (by decide) (by decide) [shape66529o0] (by decide +kernel))
private def curve66593a0 : Chart := ⟨66593,3599944,16803439,744701954669294835722509,3281754937600457420500,1383578310981918722138424092,227873716252768128995369,1004194616078293706889,-7721062150,-3268831504182317982532764499340822787,-4551852523,-1927097417493805455351765821039189024,319784,21,19⟩
private def box66593a0 := curve66593a0.asBox
private theorem pass66593a0 : window curve66593a0 box66593a0 qs29 0 20=true := by decide +kernel
private theorem no66593a0 {u v:ℤ} : ¬ Parameters curve66593a0 u v := by
  apply misses (b:=box66593a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66593a0
private def shape66593o0 : Shape 66593:=primeShape curve66593a0 (by
  constructor
  · change Nat.Prime 66593;norm_num
  · decide +kernel) no66593a0
theorem viaConic66593 : PowerfulEuclid.Cube.Primitive.SquareGoal 66593:=squareGoal (by decide +kernel) (clearNorm 66593 66593 (by norm_num) (by decide) (by decide) [shape66593o0] (by decide +kernel))
private def curve66721a0 : Chart := ⟨66721,16386615,5338556,738648675261628,327498915067821,2144795607063047967,-271031822101817,-120168939118127,-156596,123239219016283586549713,408747,-321679104544489432370147,319323,36,9⟩
private def box66721a0 := curve66721a0.asBox
private theorem pass66721a0 : window curve66721a0 box66721a0 qs29 0 10=true := by decide +kernel
private theorem no66721a0 {u v:ℤ} : ¬ Parameters curve66721a0 u v := by
  apply misses (b:=box66721a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass66721a0
private def shape66721o0 : Shape 66721:=primeShape curve66721a0 (by
  constructor
  · change Nat.Prime 66721;norm_num
  · decide +kernel) no66721a0
theorem viaConic66721 : PowerfulEuclid.Cube.Primitive.SquareGoal 66721:=squareGoal (by decide +kernel) (clearNorm 66721 66721 (by norm_num) (by decide) (by decide) [shape66721o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,0,7,3,5,23,3,31,0,3,19,29,3,0,5,3,7,0,3,5,103,3,61,7,3,0,11,3,23,5,3,109]
private def accepted : List ℕ:=[66337,66449,66529,66593,66721]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4145+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4145 {b : ℕ} (lo : 66321≤b) (hi : b<66833) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4145,by omega⟩
  have eq : 16*(4145+i.val)+1=b:=by dsimp [i];omega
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
  · exact viaConic66337
  · exact viaConic66449
  · exact viaConic66529
  · exact viaConic66593
  · exact viaConic66721
#print axioms conicRange4145
end PrimeQuartic191889.AllSmall
